"""The pluggable engines, explanations, constraints and the library API."""

import os
import re
import subprocess
import sys
import unittest

from tiny_datalog.datalog import (
    DatalogError, Engine, explain, parse, parse_goal, Program, proof,
    run_program, SafetyError, StratificationError, validate, violations)
from tiny_datalog.engines import ENGINES
from tiny_datalog.incremental import IncrementalEngine
from tiny_datalog.magic import magic_query
from tiny_datalog.semantics import stable_models, well_founded
from tests.helpers import (
    HERE, _run_datalog_cli, chain, load, program_file, query_atom)


class SemiNaiveTests(unittest.TestCase):
    def test_transitive_closure_deltas_shrink(self):
        engine = run_program(chain(10) + """
            path(X, Y) :- edge(X, Y).
            path(X, Z) :- edge(X, Y), path(Y, Z).
        """)
        self.assertEqual(len(engine.rels["path"]), 45)  # 10*9/2 pairs
        rounds = [sum(r.values()) for r in engine.stats[0]["iterations"]]
        # one new path length per round, strictly shrinking deltas
        self.assertEqual(rounds, [9, 8, 7, 6, 5, 4, 3, 2, 1, 0])

    def test_nonlinear_recursion_joins_delta_with_new_facts(self):
        # path(X,Z) :- path(X,Y), path(Y,Z) doubles path lengths per round;
        # this catches the classic semi-naive bug of missing delta-x-delta
        # combinations.
        engine = run_program(chain(9) + """
            path(X, Y) :- edge(X, Y).
            path(X, Z) :- path(X, Y), path(Y, Z).
        """)
        self.assertEqual(len(engine.rels["path"]), 36)  # 9*8/2 pairs
        # doubling needs far fewer rounds than the 9 a linear rule needs
        self.assertLess(len(engine.stats[0]["iterations"]), 8)

    def test_shipped_reachability_program(self):
        engine = run_program(load("reachability.dl"))
        self.assertEqual(len(engine.rels["path"]), 35)

    def test_facts_seed_recursive_predicate(self):
        engine = run_program("""
            reach(a).
            edge(a, b). edge(b, c).
            reach(Y) :- reach(X), edge(X, Y).
        """)
        self.assertEqual(engine.rels["reach"], {("a",), ("b",), ("c",)})


class ClassicExamplesTests(unittest.TestCase):
    """The canonical example programs of the Datalog literature."""

    def test_supply_chain_reachability(self):
        # 292 dependency facts, 12 services, one CVE: which services are
        # exposed is not readable off the data, which is the point
        text = load("supply-chain.dl")
        engine = run_program(text)
        self.assertEqual(
            {s for s, _c in engine.rels["exposed"]},
            {"pkg0", "pkg4", "pkg5", "pkg8"})
        # the derivation is the remediation path
        tree = "\n".join(explain(engine, "exposed",
                                 ("pkg4", "cve_2026_0001")))
        self.assertIn("uses(pkg4, pkg21)", tree)
        self.assertIn("vulnerable(pkg21, cve_2026_0001)   (base fact)", tree)

    def test_supply_chain_new_cve_is_incremental(self):
        # a CVE published overnight must not mean recomputing everything.
        # (That the repair equals a fresh recompute is established for
        # arbitrary programs by DifferentialFuzzTests; here we only need
        # that the incremental path handles this one.)
        inc = IncrementalEngine(load("supply-chain.dl"))
        before = {s for s, _c in inc.rels["exposed"]}
        stats = inc.insert("vulnerable(pkg40, cve_2026_0002).")
        self.assertEqual(stats["inserted"], 1)
        self.assertGreater(stats["derived"], 0)
        after = {s for s, c in inc.rels["exposed"] if c == "cve_2026_0002"}
        self.assertTrue(after > before)

    def test_lending_policy_drafts(self):
        # lesson 17: the engine catches both drafts, in different ways
        with self.assertRaises(SafetyError) as cm:
            run_program("member(iris). may_borrow(P) :- member(P), "
                        "not overdue(P, B).")
        self.assertIn("not overdue(P, B)", str(cm.exception))
        # draft 2 = the shipped facts with the staff rule unguarded; it
        # wrongly lets kim (staff AND suspended) borrow
        with self.assertRaises(SafetyError):
            run_program(load("lending-draft1.dl"))
        # the shipped draft 2 must be the final policy with only the
        # staff guard removed, so the three files cannot drift apart
        rules = lambda txt: [l for l in txt.splitlines() if ":-" in l]
        self.assertEqual(
            rules(load("lending-draft2.dl")),
            rules(load("lending.dl").replace(
                "may_borrow(P) :- staff(P), not suspended(P).",
                "may_borrow(P) :- staff(P).")))
        draft2 = run_program(load("lending-draft2.dl"))
        self.assertEqual(draft2.rels["may_borrow"],
                         {("iris",), ("kim",), ("lena",)})
        tree = "\n".join(explain(draft2, "may_borrow", ("kim",)))
        self.assertIn("may_borrow(P) :- staff(P).", tree)
        self.assertNotIn("suspended", tree)
        # draft 3 removes exactly kim; lena keeps the exemption's benefit
        final = run_program(load("lending.dl"))
        self.assertEqual(final.rels["may_borrow"], {("iris",), ("lena",)})

    def test_record_subtyping_universal_via_complement(self):
        # lesson 6: for-all as negated counterexample; cycles resolve
        # coinductively; the naive encoding is rejected
        e = run_program(load("record-subtyping.dl"))
        self.assertIn(("rich", "stream"), e.rels["sub"])
        self.assertIn(("ping", "stream"), e.rels["sub"])
        self.assertIn(("pong", "stream"), e.rels["sub"])
        self.assertNotIn(("stream", "rich"), e.rels["sub"])
        self.assertNotIn(("brok", "stream"), e.rels["sub"])
        # reflexivity holds for every type, by unfalsifiability
        types = {t for (t,) in e.rels["type"]}
        self.assertTrue(all((x, x) in e.rels["sub"] for x in types))
        with self.assertRaises(StratificationError):
            run_program("""
                field(stream, next, stream). type(X) :- field(X, _, _).
                sub(S, T) :- type(S), type(T), not badpair(S, T).
                badpair(S, T) :- field(T, F, Tp), field(S, F, Sp),
                                 not sub(Sp, Tp).
            """)

    def test_naive_subtyping_is_ambiguous_between_mu_and_nu(self):
        # lesson 6 exercise 3: the two stable models are the two
        # fixpoints, disagreeing exactly on the cyclic atom
        text = ("prim(int). field(stream, val, int). "
                "field(stream, next, stream). type(X) :- prim(X). "
                "type(X) :- field(X, _, _). "
                "sub(S, T) :- type(S), type(T), not badpair(S, T). "
                "badpair(S, T) :- field(T, F, Tp), field(S, F, Sp), "
                "not sub(Sp, Tp).")
        models = stable_models(parse(text))
        self.assertEqual(len(models), 2)
        cyclic = ("sub", ("stream", "stream"))
        self.assertEqual(sum(1 for m in models if cyclic in m), 1)

    def test_bounded_arithmetic(self):
        # lesson 14: numbers as facts; overflow is absence; the
        # relation is reversible
        e = run_program(load("bounded-arithmetic.dl"))
        self.assertIn(("n2", "n3", "n5"), e.rels["plus"])
        self.assertFalse({t for t in e.rels["plus"] if t[:2] == ("n7", "n5")})
        self.assertEqual(
            sum(1 for t in e.rels["plus"] if t[2] == "n4"), 5)

    def test_eligibility_policy(self):
        # the README's opening example: negation as an exemption, and a
        # derivation tree that names the fact doing the discriminating
        engine = run_program(load("eligibility.dl"))
        self.assertEqual(engine.rels["eligible"],
                         {("bob",), ("cyril",), ("edith",)})
        self.assertNotIn(("dana",), engine.rels["eligible"])  # employed
        self.assertEqual(engine.rels["qualifying_household"],
                         {("oak_house",), ("elm_house",)})
        tree = "\n".join(explain(engine, "eligible", ("bob",)))
        self.assertIn("qualifying_household(oak_house)", tree)
        self.assertIn("receives_pension(cyril)   (base fact)", tree)
        self.assertIn("not employed(bob)", tree)

    def test_eligibility_paradox(self):
        # the README's second demo: one plausible anti-double-dipping
        # clause turns the same policy self-referential
        text = load("eligibility-paradox.dl")
        with self.assertRaises(StratificationError) as cm:
            run_program(text)
        message = str(cm.exception)
        for pred in ("qualifying_household", "claiming", "eligible"):
            self.assertIn(pred, message)
        self.assertEqual(stable_models(parse(text)), [])
        _true, undefined = well_founded(parse(text))
        self.assertEqual(undefined, {
            ("claiming", ("oak_house",)),
            ("qualifying_household", ("oak_house",)),
            ("eligible", ("bob",)),
            ("eligible", ("cyril",)),
        })

    def test_eligibility_stable_and_underspecified(self):
        # the README's three-way verdict: one model, none, or several
        stable = run_program(load("eligibility-stable.dl"))
        self.assertEqual(stable.rels["eligible"], {("bob",), ("cyril",)})
        # elm_house is excluded by the register, not by the rules looping
        self.assertEqual(stable.rels["qualifying_household"],
                         {("oak_house",)})
        # negating only base facts forces no stratum boundary
        self.assertEqual(set(stable.program.strata.values()), {1})

        choice = parse(load("eligibility-choice.dl"))
        with self.assertRaises(StratificationError):
            run_program(load("eligibility-choice.dl"))
        models = stable_models(choice)
        self.assertEqual(len(models), 2)
        claimants = sorted(sorted(a[1][0] for a in m
                                  if a[0] == "eligible") for m in models)
        # the fork is localised: oak_house is contested (bob or cyril),
        # elm_house is settled, so edith claims in both readings
        self.assertEqual(claimants, [["bob", "edith"], ["cyril", "edith"]])
        true, undefined = well_founded(choice)
        self.assertIn(("eligible", ("edith",)), true)
        self.assertEqual({a[1][0] for a in undefined if a[0] == "eligible"},
                         {"bob", "cyril"})

    def test_family_and_ancestor(self):
        text = load("family.dl")
        engine = run_program(text)
        self.assertEqual(engine.rels["grandparent"],
                         {("abe", "carl"), ("abe", "dana")})
        self.assertEqual(engine.rels["ancestor"], {
            ("abe", "bob"), ("abe", "ann"), ("abe", "carl"),
            ("abe", "dana"), ("bob", "carl"), ("ann", "dana")})
        # the documented lesson-1 bug: everyone is their own sibling
        self.assertIn(("bob", "bob"), engine.rels["sibling"])
        # goal-directed: only bob's descendants are derived (exactly one
        # ancestor#bf fact, against six in the full relation)
        mengine, answers = magic_query(parse(text),
                                       query_atom("ancestor(bob, X)"))
        self.assertEqual(answers, {("bob", "carl")})
        self.assertEqual(len(mengine.rels["ancestor#bf"]), 1)

    def test_same_generation(self):
        # the classic magic-sets benchmark: cal and dee are cousins
        text = load("same-generation.dl")
        engine = run_program(text)
        self.assertEqual(
            {t for t in engine.rels["sg"] if t[0] != t[1]},
            {("ann", "bob"), ("bob", "ann"), ("cal", "dee"), ("dee", "cal")})
        _m, answers = magic_query(parse(text), query_atom("sg(cal, Y)"))
        self.assertEqual(answers, {("cal", "cal"), ("cal", "dee")})

    def test_tweety_default_reasoning(self):
        # birds fly unless known to be abnormal; penguins are abnormal
        engine = run_program(load("tweety.dl"))
        self.assertEqual(engine.rels["flies"], {("tweety",)})

    def test_barber_paradox(self):
        # the barber shaves exactly those who do not shave themselves
        text = load("barber.dl")
        with self.assertRaises(StratificationError):
            run_program(text)
        clauses = parse(text)
        self.assertEqual(stable_models(clauses), [])
        true, undef = well_founded(clauses)
        self.assertEqual(undef, {("shaves", ("barber", "barber"))})
        self.assertIn(("shaves", ("barber", "plato")), true)

    def test_even_odd_mutual_recursion(self):
        engine = run_program(load("even-odd.dl"))
        self.assertEqual(engine.rels["odd"], {
            ("n1", "n2"), ("n2", "n3"), ("n3", "n4"), ("n4", "n5"),
            ("n1", "n4"), ("n2", "n5")})
        self.assertEqual(engine.rels["even"], {
            ("n1", "n3"), ("n2", "n4"), ("n3", "n5"), ("n1", "n5")})
        strata = engine.program.strata
        self.assertEqual(strata["odd"], strata["even"])

    def test_andersen_points_to(self):
        # field-insensitive Andersen-style pointer analysis:
        # v1 = new h1; v2 = new h2; v3 = v1; *v3 = v2; v4 = *v3
        engine = run_program(load("points-to.dl"))
        self.assertEqual(engine.rels["pt"], {
            ("v1", "h1"), ("v2", "h2"), ("v3", "h1"), ("v4", "h2")})
        self.assertEqual(engine.rels["hpt"], {("h1", "h2")})


class MagicSetTests(unittest.TestCase):
    TC = """
        path(X, Y) :- edge(X, Y).
        path(X, Z) :- edge(X, Y), path(Y, Z).
    """

    def test_bound_first_argument_prunes_derivation(self):
        clauses = parse(chain(10) + self.TC)
        engine, answers = magic_query(clauses, query_atom("path(n5, X)"))
        self.assertEqual(answers,
                         {("n5", "n%d" % j) for j in range(6, 11)})
        # only paths reachable from the demanded start points are derived:
        # pairs within n5..n10 (15) instead of the full closure (45)
        self.assertEqual(len(engine.rels["path#bf"]), 15)
        self.assertEqual(engine.rels["magic#path#bf"],
                         {("n%d" % i,) for i in range(5, 11)})

    def test_bound_second_argument_uses_multiple_adornments(self):
        clauses = parse(chain(10) + self.TC)
        _engine, answers = magic_query(clauses, query_atom("path(X, n10)"))
        self.assertEqual(answers,
                         {("n%d" % i, "n10") for i in range(1, 10)})

    def test_matches_full_evaluation_with_negation_fallback(self):
        text = """
            node(a). node(b). node(c). node(d).
            edge(a, b). edge(b, c).
            reach(a).
            reach(Y) :- reach(X), edge(X, Y).
            unreached(X) :- node(X), not reach(X).
        """
        _engine, answers = magic_query(parse(text), query_atom("unreached(X)"))
        self.assertEqual(answers, {("d",)})

    def test_idb_facts_survive_the_rewriting(self):
        text = """
            reach(a).
            edge(a, b). edge(b, c).
            reach(Y) :- reach(X), edge(X, Y).
        """
        _engine, answers = magic_query(parse(text), query_atom("reach(X)"))
        self.assertEqual(answers, {("a",), ("b",), ("c",)})

    def test_edb_query_passes_through(self):
        clauses = parse(chain(10) + self.TC)
        _engine, answers = magic_query(clauses, query_atom("edge(n1, X)"))
        self.assertEqual(answers, {("n1", "n2")})

    def test_cafe_foodary_magic_matches_full(self):
        clauses = parse(load("cafe-foodary.dl"))
        _engine, answers = magic_query(clauses, query_atom("eats_in_cafe(X)"))
        self.assertEqual(answers, {("bob",), ("carol",)})

    def test_cafe_paradox_still_rejected_under_magic(self):
        # the negated subgoal pulls in the original cycle untransformed
        clauses = parse(load("cafe-paradox.dl"))
        with self.assertRaises(StratificationError):
            magic_query(clauses, query_atom("eats_at_home(alice)"))


class AggregationTests(unittest.TestCase):
    SPEND = """
        charge(alice, groceries, 120).  charge(alice, transport, 60).
        charge(bob, groceries, 90).     charge(bob, rent, 900).
        total(P, sum(A))    :- charge(P, C, A).
        howmany(P, count(C)) :- charge(P, C, A).
        cheapest(P, min(A)) :- charge(P, C, A).
        biggest(P, max(A))  :- charge(P, C, A).
    """

    def test_group_and_fold(self):
        engine = run_program(self.SPEND)
        self.assertEqual(engine.rels["total"],
                         {("alice", 180), ("bob", 990)})
        self.assertEqual(engine.rels["howmany"],
                         {("alice", 2), ("bob", 2)})
        self.assertEqual(engine.rels["cheapest"],
                         {("alice", 60), ("bob", 90)})
        self.assertEqual(engine.rels["biggest"],
                         {("alice", 120), ("bob", 900)})

    def test_aggregation_over_recursion_stratifies(self):
        engine = run_program(load("reachability.dl") + """
            reach_count(X, count(Y)) :- path(X, Y).
        """)
        self.assertIn(("n1", 9), engine.rels["reach_count"])
        strata = engine.program.strata
        self.assertLess(strata["path"], strata["reach_count"])

    def test_aggregate_cycle_rejected_as_aggregation(self):
        with self.assertRaises(StratificationError) as cm:
            run_program("p(a, 1). q(count(X)) :- q(Y), p(X, N).")
        self.assertIn("aggregation", str(cm.exception))

    def test_aggregates_range_over_solutions_not_values(self):
        # SQL semantics: two DIFFERENT charges of 50 both count (rows are
        # distinct solutions), and count is independent of which bound
        # variable is named
        engine = run_program("""
            charge(alice, a, 50).  charge(alice, b, 50).
            spent(P, sum(A)) :- charge(P, C, A).
            rows_c(P, count(C)) :- charge(P, C, A).
            rows_a(P, count(A)) :- charge(P, C, A).
        """)
        self.assertEqual(engine.rels["spent"], {("alice", 100)})
        self.assertEqual(engine.rels["rows_c"], engine.rels["rows_a"])

    def test_identical_solutions_still_count_once(self):
        # the same solution reached through two rule paths is one row
        engine = run_program("""
            charge(alice, a, 50).
            pay(P, C, A) :- charge(P, C, A).
            pay(P, C, A) :- charge(P, C, A), charge(P, C, A).
            spent(P, sum(A)) :- pay(P, C, A).
        """)
        self.assertEqual(engine.rels["spent"], {("alice", 50)})

    def test_sum_over_non_numeric_rejected(self):
        with self.assertRaises(DatalogError):
            run_program("q(alice, home). t(P, sum(W)) :- q(P, W).")

    def test_magic_falls_back_to_full_for_aggregates(self):
        clauses = parse(self.SPEND)
        _e, answers = magic_query(clauses, query_atom("total(alice, X)"))
        self.assertEqual(answers, {("alice", 180)})

    def test_aggregate_fact_and_double_aggregate_rejected(self):
        with self.assertRaises(SafetyError):
            run_program("t(sum(X)).")
        with self.assertRaises(SafetyError):
            run_program("q(a, 1). t(sum(X), count(Y)) :- q(X, Y).")


class NaiveAndExplainTests(unittest.TestCase):
    def test_naive_matches_seminaive(self):
        text = load("reachability.dl")
        fast = run_program(text)
        slow = Engine(Program(parse(text)), naive=True)
        slow.run()
        self.assertEqual(dict(fast.rels), dict(slow.rels))
        # naive rederives: total tuples produced far exceeds the relation
        produced = sum(slow.stats[0]["produced"])
        self.assertGreater(produced, len(slow.rels["path"]))

    def test_explain_builds_wellfounded_tree(self):
        engine = run_program(load("reachability.dl"))
        lines = explain(engine, "path", ("n1", "n3"))
        self.assertIn("(base fact)", "\n".join(lines))
        self.assertIn("[via", lines[0])
        # the fact never justifies itself
        self.assertEqual(
            sum(1 for l in lines if l.strip().startswith("path(n1, n3)")), 1)

    def test_explain_aggregate_shows_group(self):
        engine = run_program(AggregationTests.SPEND)
        lines = explain(engine, "total", ("alice", 180))
        self.assertIn("sum over 2 body solutions", "\n".join(lines))


class WhyNotTests(unittest.TestCase):
    """--explain on an absent ground fact reports, per candidate rule,
    the first literal the join dies at; a negated blocker gets its
    complement explained inline."""

    def lines(self, text, pred, tup):
        from tiny_datalog.datalog import whynot
        return "\n".join(whynot(run_program(text), pred, tup))

    def test_negated_blocker_explains_the_complement(self):
        out = self.lines(load("lending.dl"), "may_borrow", ("kim",))
        self.assertIn("blocked at: not suspended(kim)", out)
        self.assertIn("suspended(kim)   (base fact)", out)
        # jon dies at a DERIVED blocker, whose derivation is inlined
        out = self.lines(load("lending.dl"), "may_borrow", ("jon",))
        self.assertIn("has_overdue(jon)   [via", out)
        self.assertIn("overdue(jon, book_a)   (base fact)", out)
        self.assertIn("blocked at: staff(jon) -- no matching fact", out)

    def test_positive_blocker_shows_partial_bindings(self):
        out = self.lines(load("eligibility.dl"), "eligible", ("zeb",))
        self.assertIn("blocked at: member(zeb, H) -- no matching fact", out)

    def test_edb_absence_is_reported_plainly(self):
        out = self.lines("p(a). q(X) :- p(X).", "p", ("z",))
        self.assertIn("not a stated fact", out)

    def test_explain_indents_each_premise_under_its_conclusion(self):
        e = run_program("a(x). b(X) :- a(X). c(X) :- b(X)."
                        "d(X) :- c(X), a(X).")
        self.assertEqual(explain(e, "d", ("x",)), [
            "d(x)   [via d(X) :- c(X), a(X).]",
            "  c(x)   [via c(X) :- b(X).]",
            "    b(x)   [via b(X) :- a(X).]",
            "      a(x)   (base fact)",
            "  a(x)   (base fact)"])

    def test_whynot_names_each_rule_before_its_blocker(self):
        self.assertEqual(
            self.lines("a(x). b(y). c(X) :- a(X), b(X).", "c", ("x",)),
            "c(x) is not derived.  Per rule:\n"
            "  via c(X) :- a(X), b(X).\n"
            "    blocked at: b(x) -- no matching fact")
        self.assertEqual(
            self.lines("e(a, 1). e(a, 2). t(X, sum(V)) :- e(X, V).",
                       "t", ("a", 5)),
            "t(a, 5) is not derived.  Per rule:\n"
            "  via t(X, sum(V)) :- e(X, V).\n"
            "    blocked: the group exists, but its sum is 3, not 5")

    def test_trace_reports_sizes_and_hottest_rules(self):
        r = subprocess.run(
            [sys.executable, os.path.join(HERE, "datalog.py"), "--trace",
             os.path.join(HERE, "programs", "supply-chain.dl")],
            capture_output=True, text=True)
        self.assertIn("sizes: exposed=4, uses=8457", r.stdout)
        self.assertIn("hottest rules:", r.stdout)
        self.assertIn("uses(X, Z) :- depends(X, Y), uses(Y, Z).", r.stdout)


class ExplainDeterminismTests(unittest.TestCase):
    """A fact with several derivations must get the same tree on every
    run.  The index tables --explain searches are built from sets, whose
    order follows the hash seed, so this runs under several seeds."""

    def test_same_tree_under_every_hash_seed(self):
        outs = set()
        for seed in ("1", "2", "3", "4"):
            r = subprocess.run(
                [sys.executable, os.path.join(HERE, "datalog.py"),
                 "--explain", "triple(dana, type, person)",
                 os.path.join(HERE, "programs", "kg.dl")],
                capture_output=True, text=True,
                env=dict(os.environ, PYTHONHASHSEED=seed))
            outs.add(r.stdout)
        self.assertEqual(len(outs), 1, outs)

    def test_same_why_not_under_every_hash_seed(self):
        # six bodies get as far as the last literal; the report names one
        path = program_file("e(a, z). e(a, y). e(a, x). e(a, w). e(a, v)."
                            "e(a, u). p(X, Z) :- e(X, Y), f(Y, Z). f(q, b).")
        self.addCleanup(os.unlink, path)
        for seed in ("1", "2", "3", "4"):
            r = subprocess.run(
                [sys.executable, os.path.join(HERE, "datalog.py"),
                 "--explain", "p(a, b)", path],
                capture_output=True, text=True,
                env=dict(os.environ, PYTHONHASHSEED=seed))
            self.assertIn("blocked at: f(u, b)", r.stdout)


class LibraryAPITests(unittest.TestCase):
    """Calling the engine from Python: Engine.query answers as dicts,
    and run_program(facts=...) feeds rows in without Datalog text."""

    RULES = ("uses(X, Y) :- depends(X, Y).\n"
             "uses(X, Z) :- depends(X, Y), uses(Y, Z).\n"
             "exposed(S, C) :- service(S), uses(S, L), vulnerable(L, C).\n")

    def test_query_answers_are_dicts_in_sorted_order(self):
        e = run_program(load("supply-chain.dl"))
        answers = e.query("exposed(S, C)")
        self.assertEqual(answers[0], {"S": "pkg0", "C": "cve_2026_0001"})
        self.assertEqual(len(answers), 4)
        self.assertEqual(answers, sorted(answers, key=lambda a: a["S"]))

    def test_query_constants_repeats_and_anonymous_variables(self):
        e = run_program("e(a, b). e(b, b). e(c, d).")
        self.assertEqual(e.query("e(X, X)"), [{"X": "b"}])
        self.assertEqual(e.query("e(a, Y)"), [{"Y": "b"}])
        self.assertEqual(e.query("e(X, _)"),
                         [{"X": "a"}, {"X": "b"}, {"X": "c"}])
        self.assertEqual(e.query("e(a, b)"), [{}])        # ground: holds
        self.assertEqual(e.query("e(a, d)"), [])          # ground: does not
        self.assertEqual(e.query("nothing(X)"), [])       # unknown: no answers
        self.assertEqual(e.query(parse_goal("e(c, Y)")), [{"Y": "d"}])
        with self.assertRaises(DatalogError):
            e.query("e(X)")                               # wrong arity

    def test_facts_from_python_data(self):
        e = run_program(self.RULES, facts={
            "depends": [("app", "lib"), ["lib", "core"]],
            "service": ["app"],                           # bare one-column rows
            "vulnerable": {("core", "cve_1"), ("core", 2)}})
        self.assertEqual(e.query("exposed(S, C)"),
                         [{"S": "app", "C": 2}, {"S": "app", "C": "cve_1"}])
        # they are base facts like any other: explain says so
        self.assertIn("(base fact)",
                      "\n".join(explain(e, "depends", ("app", "lib"))))

    def test_python_facts_meet_text_facts(self):
        e = run_program(self.RULES + "service(app). depends(lib, core).",
                        facts={"depends": [("app", "lib")],
                               "vulnerable": [("core", "cve_1")]})
        self.assertEqual(e.query("exposed(app, C)"), [{"C": "cve_1"}])

    def test_bad_python_facts_are_refused(self):
        for facts, says in (
                ({"depends": [("a",)]}, "arity"),          # rules say 2
                ({"Depends": [("a", "b")]}, "predicate"),
                ({"not": [("a",)]}, "predicate"),
                ({"service": [(True,)]}, "True"),
                ({"service": [(None,)]}, "None"),
                ({"service": [(float("nan"),)]}, "nan")):
            with self.subTest(facts=facts):
                with self.assertRaises(DatalogError) as cm:
                    run_program(self.RULES, facts=facts)
                self.assertIn(says, str(cm.exception))

    def test_a_string_is_not_a_collection_of_rows(self):
        for rows in ("abc", b"abc"):
            with self.assertRaisesRegex(DatalogError, "collection of rows"):
                run_program("r(X) :- q(X).", facts={"q": rows})
        e = run_program("r(X) :- q(X).", facts={"q": ["abc"]})
        self.assertEqual(e.query("r(X)"), [{"X": "abc"}])

    def test_explain_does_not_invent_a_base_fact(self):
        e = run_program("member(alice). approved(X) :- member(X).")
        self.assertEqual(explain(e, "approved", ("bob",)), [
            "approved(bob) is not derived.  Per rule:",
            "  via approved(X) :- member(X).",
            "    blocked at: member(bob) -- no matching fact"])
        for pred, tup in (("member", ("bob",)), ("nosuch", ("x", 1))):
            self.assertNotIn("base fact", "\n".join(explain(e, pred, tup)))
            self.assertEqual(proof(e, pred, tup), [])

    def test_the_top_level_has_what_the_readme_uses(self):
        import tiny_datalog
        for name in tiny_datalog.__all__:
            self.assertTrue(hasattr(tiny_datalog, name), name)
        self.assertTrue(tiny_datalog.lint(parse("p(X) :- q(X), X < 1, X > 2. "
                                                "q(1).")))
        clauses = tiny_datalog.assume(parse("q(1). :- q(2)."), "q(2).")
        for engine in ENGINES.values():
            self.assertEqual(tiny_datalog.violations(
                engine(clauses).counterexamples()), [(clauses[1], [{}])])

    def test_a_proof_is_data(self):
        import json
        e = run_program(
            "e(a, b, 1). e(b, c, 2). e(b, d, 9). shut(d). "
            "ok(X, Y) :- e(X, Y, W), W < 5, not shut(Y). "
            "reach(X, Y) :- ok(X, Y). reach(X, Z) :- reach(X, Y), ok(Y, Z). "
            "n(count(Y)) :- reach(a, Y). alone(X) :- shut(X), e(_, X, _).")
        steps = proof(e, "reach", ("a", "c"))
        self.assertEqual([(s.pred, s.args) for s in steps], [
            ("reach", ("a", "c")), ("reach", ("a", "b")),
            ("ok", ("a", "b")), ("e", ("a", "b", 1)),
            ("ok", ("b", "c")), ("e", ("b", "c", 2))])
        self.assertEqual(steps[0].substitution, {"X": "a", "Y": "b", "Z": "c"})
        self.assertEqual([(p.kind, str(p)) for p in steps[2].premises], [
            ("fact", "e(a, b, 1)"), ("comparison", "1 < 5"),
            ("absent", "not shut(b)")])
        self.assertEqual((steps[3].rule, steps[3].premises), (None, ()))
        out = json.loads(json.dumps([s.as_dict() for s in steps]))
        self.assertEqual(out[0]["rule"],
                         "reach(X, Z) :- reach(X, Y), ok(Y, Z).")
        self.assertEqual(out[0]["premises"][1], {
            "kind": "fact", "text": "ok(b, c)", "pred": "ok",
            "args": ["b", "c"]})
        # an aggregate says what it folded; `_` binds no name
        (total,) = proof(e, "n", (2,))
        self.assertEqual((total.values, total.premises), (("b", "c"), ()))
        self.assertEqual(proof(e, "alone", ("d",))[0].substitution,
                         {"X": "d"})
        # flat, so depth is no limit
        e = run_program(chain(1500) + "r(n1). r(Y) :- r(X), edge(X, Y).")
        deep = proof(e, "r", ("n1500",))
        self.assertEqual(len(deep), 2 * 1500 - 1)
        json.dumps([s.as_dict() for s in deep])


class EngineRegistryTests(unittest.TestCase):
    """The three tiers: core.py (the language), the pluggable engines of
    engines.py, and the extensions.  Pins the registry's interface, the
    --engine flag, and the re-exports that keep pre-split imports from
    tiny_datalog.datalog working."""

    def test_every_engine_checks_safety_up_front_and_checks_constraints(self):
        # a constraint changes no answer, and every engine reports the
        # base engine's counterexamples, `_` included until reported
        text = ("p(a). p(b). q(X) :- p(X). :- q(c). :- q(X), X != a."
                ":- p(_). :- not r(a).")
        reference = run_program(text)
        for name, strategy in ENGINES.items():
            with self.subTest(engine=name):
                with self.assertRaises(SafetyError):
                    strategy(parse("p(a). q(X, Y) :- p(X)."))
                with self.assertRaisesRegex(SafetyError, "negated"):
                    strategy(parse("p(a). :- not p(X)."))
                engine = strategy(parse(text))
                self.assertEqual(engine.answers(query_atom("q(X)")),
                                 {("a",), ("b",)})
                # in any order: the base engine's raw form is a join's
                as_sets = lambda found: [(c, {tuple(sorted(s.items()))
                                              for s in subs})
                                         for c, subs in found]
                self.assertEqual(as_sets(engine.counterexamples()),
                                 as_sets(reference._counterexamples()))

    def test_a_constraint_that_fails_to_evaluate_fails_no_query(self):
        # found by the fuzzer: magic answers an aggregate's query by
        # evaluating everything, constraint rules once included
        clauses = parse("q(c, b). s1(Z) :- q(Z, Y). a1(count(X)) :- s1(X)."
                        ":- X > Z, s1(Z), a1(X).")
        for name, strategy in ENGINES.items():
            with self.subTest(engine=name):
                engine = strategy(clauses)
                self.assertEqual(engine.answers(query_atom("a1(X)")), {(1,)})
                with self.assertRaisesRegex(DatalogError, "cannot order"):
                    engine.counterexamples()

    def test_registry_lists_the_seven_engines_and_the_cli_offers_them(self):
        from tiny_datalog import datalog
        self.assertEqual(list(ENGINES),
                         ["seminaive", "naive", "magic", "tabling", "slg",
                          "sql", "generic"])
        self.assertEqual(datalog.ENGINE_NAMES, list(ENGINES))

    def test_every_engine_answers_sets_of_ground_tuples(self):
        clauses = parse(load("family.dl"))
        for name, strategy in ENGINES.items():
            with self.subTest(engine=name):
                self.assertTrue(strategy.handles(clauses))
                run = strategy(clauses)
                self.assertEqual(run.answers(query_atom("ancestor(abe, X)")),
                                 {("abe", "ann"), ("abe", "bob"),
                                  ("abe", "carl"), ("abe", "dana")})
                self.assertEqual(run.answers(query_atom("ancestor(abe, ann)")),
                                 {("abe", "ann")})
                with self.assertRaises(SafetyError):   # wrong arity
                    run.answers(query_atom("ancestor(abe)"))

    def test_every_engine_handles_aggregates(self):
        clauses = parse("p(a, 1). p(b, 2). t(sum(X)) :- p(K, X).")
        for name, engine in ENGINES.items():
            with self.subTest(engine=name):
                self.assertTrue(engine.handles(clauses))
                self.assertEqual(
                    engine(clauses).answers(query_atom("t(X)")), {(3,)})

    def test_every_engine_refuses_an_unstratified_program(self):
        clauses = parse("p(a). q(X) :- p(X), not q(X).")
        for name, strategy in ENGINES.items():
            with self.subTest(engine=name):
                with self.assertRaises(StratificationError):
                    strategy(clauses)

    def test_core_imports_no_engine_or_extension(self):
        with open(os.path.join(HERE, "tiny_datalog", "core.py")) as fh:
            self.assertNotIn("from tiny_datalog", fh.read())

    def test_datalog_reexports_everything_core_defines(self):
        import ast
        from tiny_datalog import core, datalog
        with open(core.__file__) as fh:
            tree = ast.parse(fh.read())
        names = set()
        for node in tree.body:
            if isinstance(node, (ast.FunctionDef, ast.ClassDef)):
                names.add(node.name)
            elif isinstance(node, ast.Assign):
                names |= {t.id for t in node.targets
                          if isinstance(t, ast.Name)}
        self.assertGreater(len(names), 40)
        for name in sorted(names):
            with self.subTest(name=name):
                self.assertIs(getattr(datalog, name), getattr(core, name))

    def test_old_private_names_still_point_at_the_public_ones(self):
        from tiny_datalog import core
        for old, new in (("_match", "match"), ("_aggregate_of", "aggregate_of"),
                         ("_sort_key", "sort_key"),
                         ("_parse_query_atom", "parse_query_atom")):
            self.assertIs(getattr(core, old), getattr(core, new))
        for old, new in (("_rule_substitutions", "substitutions"),
                         ("_eval_rule", "eval_rule"),
                         ("_instantiate", "instantiate")):
            self.assertIs(getattr(Engine, old), getattr(Engine, new))

    @staticmethod
    def cli(*args):
        return subprocess.run(
            [sys.executable, os.path.join(HERE, "datalog.py")] + list(args),
            capture_output=True, text=True, cwd=HERE)

    def test_engine_flag_prints_the_same_answers_from_every_engine(self):
        outputs = {}
        for name in ENGINES:
            r = self.cli("--engine", name, "-q", "path(n5, X)",
                         "-q", "path(n1, n3)", "programs/reachability.dl")
            self.assertEqual(r.returncode, 0, r.stderr)
            # the first line may carry the engine's tag, e.g. "[magic]"
            outputs[name] = re.sub(r"   \[\w+\]$", "", r.stdout,
                                   flags=re.M)
        self.assertIn("path(n5, n6).", outputs["seminaive"])
        for name, out in outputs.items():
            with self.subTest(engine=name):
                self.assertEqual(out, outputs["seminaive"])

    def test_old_flags_are_shorthands_for_engine(self):
        for flag, name in (("--naive", "naive"), ("--magic", "magic")):
            with self.subTest(flag=flag):
                old = self.cli(flag, "-q", "ancestor(abe, X)",
                               "programs/family.dl")
                new = self.cli("--engine", name, "-q", "ancestor(abe, X)",
                               "programs/family.dl")
                self.assertEqual(old.returncode, 0, old.stderr)
                self.assertEqual(old.stdout, new.stdout)

    def test_engine_flag_refusals(self):
        for args, says in (
                (["--naive", "--engine", "magic", "-q", "edge(X, Y)"],
                 "--naive contradicts --engine magic"),
                (["--engine", "tabling"],
                 "--engine tabling requires at least one -q"),
                (["--engine", "magic", "-q", "path(n5, X)",
                  "-e", "path(n5, n6)"], "--explain needs a bottom-up engine")):
            with self.subTest(args=args):
                r = self.cli(*(args + ["programs/reachability.dl"]))
                self.assertEqual(r.returncode, 1)
                self.assertIn(says, r.stderr)

    def test_tabling_trace_reports_its_tables(self):
        r = self.cli("--engine", "tabling", "--trace", "-q",
                     "ancestor(abe, X)", "programs/family.dl")
        self.assertEqual(r.returncode, 0, r.stderr)
        self.assertIn("?- ancestor(abe, X)   [tabled]", r.stdout)
        self.assertRegex(r.stdout, r"\[tabling\] \d+ subgoal tables")

    def test_slg_engine_answers_and_traces(self):
        r = self.cli("--engine", "slg", "--trace", "-q",
                     "ancestor(abe, X)", "programs/family.dl")
        self.assertEqual(r.returncode, 0, r.stderr)
        self.assertIn("?- ancestor(abe, X)   [slg]", r.stdout)
        self.assertRegex(r.stdout,
                         r"\[slg\] \d+ subgoal tables, \d+ completions")
        r = self.cli("--engine", "slg", "-q", "win(X)",
                     "exercises/15-answers.dl")
        self.assertEqual(r.returncode, 2)
        self.assertIn("slg.py runs this one", r.stderr)

    def test_every_engine_refuses_a_retraction(self):
        # magic sets used to drop the flag as it specialised the rules,
        # and so assert the fact being taken back
        for text in ("p(a)~. p(X) :- seed(X). seed(b).",
                     "p(a)~. p(b).",
                     "seed(b)~. p(X) :- seed(X). seed(c)."):
            for name, strategy in ENGINES.items():
                with self.subTest(program=text, engine=name):
                    with self.assertRaisesRegex(DatalogError, "retraction"):
                        strategy(parse(text)).answers(query_atom("p(X)"))
            with self.assertRaisesRegex(DatalogError, "retraction"):
                magic_query(parse(text), query_atom("p(X)"))


class ConstraintTests(unittest.TestCase):
    TEXT = ("manages(ann, bob). manages(bob, cat). manages(cat, ann)."
            "reports(X, Y) :- manages(Y, X)."
            "reports(X, Z) :- manages(Y, X), reports(Y, Z).")

    def test_parse_and_print(self):
        c = parse(":- p(X), not q(X), X != a.")[0]
        self.assertTrue(c.constraint)
        self.assertEqual(str(c), ":- p(X), not q(X), X != a.")
        self.assertEqual(parse(str(c)), [c])

    def test_violations_are_counterexamples(self):
        e = run_program(self.TEXT + ":- reports(X, X).")
        [(c, found)] = e.violations()
        self.assertEqual([s["X"] for s in found], ["ann", "bob", "cat"])
        self.assertNotIn("#constraint", e.rels)       # derives nothing
        self.assertEqual(run_program(self.TEXT.replace("manages(cat, ann).", "")
                                     + ":- reports(X, X).").violations(), [])

    def test_constraints_with_negation_and_comparisons(self):
        e = run_program("age(ann, 15). age(bob, 40). signed(bob)."
                        ":- age(P, A), A < 18, not guardian(P)."
                        ":- age(P, A), A >= 18, not signed(P).")
        self.assertEqual([[s["P"] for s in f] for _c, f in e.violations()],
                         [["ann"]])

    def test_constraint_safety(self):
        with self.assertRaisesRegex(SafetyError, "variable X of negated"):
            run_program("p(a). :- not p(X).")
        # a ground negation is fine: "p must hold"
        self.assertEqual(len(run_program("q(a). :- not p.").violations()), 1)

    def test_anonymous_variables_are_not_reported(self):
        # like query(): the parser's names for `_` stay internal
        e = run_program("p(1). p(2). q(1, a). q(1, b). :- p(_). :- q(X, _).")
        self.assertEqual([f for _c, f in e.violations()], [[{}], [{"X": 1}]])

    def test_modules_that_would_ignore_constraints_refuse_them(self):
        clauses = parse(self.TEXT + ":- reports(X, X).")
        with self.assertRaisesRegex(SafetyError, "integrity constraints"):
            validate(clauses)
        with self.assertRaisesRegex(SafetyError, "integrity constraints"):
            stable_models(clauses)
        # the goal-directed engines ask each constraint as a query of
        # its own; no other answer depends on one
        atom = query_atom("reports(ann, Y)")
        for name in ("magic", "tabling", "slg"):
            engine = ENGINES[name](clauses)
            self.assertEqual(engine.answers(atom),
                             ENGINES["seminaive"](clauses).answers(atom))
            self.assertEqual(violations(engine.counterexamples()),
                             run_program(self.TEXT + ":- reports(X, X).")
                             .violations())

    def test_cli_reports_and_exits_3(self):
        code, out, _ = _run_datalog_cli(self, self.TEXT + ":- reports(X, X).")
        self.assertEqual(code, 3)
        self.assertIn("constraint violated: :- reports(X, X).", out)
        self.assertIn("   reports(ann, ann)\n", out)
        self.assertIn("(3 counterexamples)", out)
        code, out, _ = _run_datalog_cli(
            self, self.TEXT + ":- manages(X, X).", "-q", "reports(ann, Y)")
        self.assertEqual(code, 0)
        self.assertIn("1 integrity constraint checked: none violated", out)

    def test_cli_goal_directed_engines_check_constraints_too(self):
        for flags in (["--magic"], ["--engine", "tabling"],
                      ["--engine", "slg"]):
            with self.subTest(flags=flags):
                code, out, _err = _run_datalog_cli(
                    self, self.TEXT + ":- reports(X, X).", *flags,
                    "-q", "reports(ann, Y)")
                self.assertEqual(code, 3)
                self.assertIn("   reports(ann, ann)\n", out)
                self.assertIn("(3 counterexamples)", out)
                code, out, _err = _run_datalog_cli(
                    self, self.TEXT + ":- manages(X, X).", *flags,
                    "-q", "reports(ann, Y)")
                self.assertEqual(code, 0)
                self.assertIn("1 integrity constraint checked: none "
                              "violated", out)
        # --models still lists the models of the rules alone
        _code, _out, err = _run_datalog_cli(
            self, self.TEXT + ":- reports(X, X).", "--models")
        self.assertIn("1 integrity constraint not checked", err)

    def test_incremental_checks_the_repaired_state(self):
        inc = IncrementalEngine(self.TEXT + ":- reports(X, X).")
        self.assertEqual(len(inc.violations()[0][1]), 3)
        inc.delete("manages(cat, ann).")
        self.assertEqual(inc.violations(), [])
        inc.insert("manages(cat, cat).")
        self.assertEqual([s["X"] for s in inc.violations()[0][1]], ["cat"])


class AssumeTests(unittest.TestCase):
    TEXT = "edge(a, b). edge(b, c). path(X, Y) :- edge(X, Y)." \
           "path(X, Z) :- edge(X, Y), path(Y, Z). :- path(X, X)."

    def test_assume_adds_and_removes_facts(self):
        code, out, _ = _run_datalog_cli(self, self.TEXT, "--assume",
                                        "edge(c, d). edge(a, b)~.",
                                        "-q", "path(X, d)")
        self.assertEqual(code, 0)
        self.assertIn("path(b, d).", out)
        self.assertNotIn("path(a, d).", out)

    def test_assumption_that_breaks_a_constraint(self):
        code, out, _ = _run_datalog_cli(self, self.TEXT,
                                        "--assume", "edge(c, a).")
        self.assertEqual(code, 3)
        self.assertIn("(3 counterexamples)", out)

    def test_assume_refuses_rules_and_unstated_retractions(self):
        for script, msg in (("p(X) :- edge(X, Y).", "not rules"),
                            ("edge(z, z)~.", "does not state it")):
            code, _out, err = _run_datalog_cli(self, self.TEXT,
                                               "--assume", script)
            self.assertEqual(code, 1)
            self.assertIn(msg, err)
