"""Semirings, Prolog, subsumption, containment and the chase."""

import os
import re
import random
import subprocess
import sys
import tempfile
import unittest

from tiny_datalog import chase, containment, prolog, subsumption
from tiny_datalog.datalog import (
    _sort_key, Atom, DatalogError, match_answers, parse, parse_goal,
    run_program, SafetyError, StratificationError, Var)
from tiny_datalog.incremental import IncrementalEngine
from tiny_datalog.semantics import stable_models, well_founded
from tiny_datalog.semiring import run_semiring
from tiny_datalog.slg import SLGEngine
from tiny_datalog.tabling import TabledEngine
from tests.helpers import HERE, chain, load, query_atom, run_cli


ROUTES = load("routes.dl")


class SemiringTests(unittest.TestCase):
    def test_viterbi_weights_may_be_exactly_zero_or_one(self):
        eng = run_semiring("e(a, b) @ 0. e(b, c) @ 1. p(X, Y) :- e(X, Y).",
                           "viterbi")
        self.assertEqual(eng.rels["p"], {("b", "c"): 1.0})   # 0 is no path
        for w in ("1.5", "-0.1"):
            with self.subTest(weight=w):
                with self.assertRaisesRegex(DatalogError, "must lie in"):
                    run_semiring("e(a, b) @ %s." % w, "viterbi")

    def test_minplus_shortest_paths(self):
        eng = run_semiring(ROUTES, "minplus")
        self.assertEqual(eng.value("path", ("a", "d")), 4)  # a-c-d / a-b-c-d
        self.assertEqual(eng.value("path", ("a", "e")), 7)
        self.assertEqual(eng.value("path", ("b", "d")), 3)  # b-c-d beats b-d

    def test_count_distinct_derivations(self):
        eng = run_semiring(ROUTES, "count")
        self.assertEqual(eng.value("path", ("a", "d")), 3)
        self.assertEqual(eng.value("path", ("a", "e")), 3)
        self.assertEqual(eng.value("path", ("b", "d")), 2)

    def test_why_provenance_minimal_witnesses(self):
        eng = run_semiring(ROUTES, "why")
        witnesses = eng.value("path", ("b", "d"))
        self.assertEqual(witnesses, frozenset([
            frozenset(["edge(b, d)"]),
            frozenset(["edge(b, c)", "edge(c, d)"]),
        ]))

    def test_bool_semiring_matches_core_engine(self):
        eng = run_semiring(ROUTES, "bool")
        core = run_program(ROUTES)
        self.assertEqual(set(eng.rels["path"]), core.rels["path"])

    def test_viterbi_best_derivation(self):
        eng = run_semiring(load("prob-reach.dl"), "viterbi")
        # best route s-a-t (0.81) beats s-b-t (0.475) and s-a-b-t (0.684)
        self.assertAlmostEqual(eng.value("reach", ("s", "t")), 0.81)

    def test_duplicate_facts_count_once(self):
        eng = run_semiring(
            "edge(a, b). edge(a, b). path(X, Y) :- edge(X, Y).", "count")
        self.assertEqual(eng.value("path", ("a", "b")), 1)

    def test_negation_rejected(self):
        with self.assertRaises(DatalogError):
            run_semiring("p(a). q(X) :- p(X), not r(X).", "bool")

    def test_counting_cycles_diverges_with_clear_error(self):
        with self.assertRaises(DatalogError):
            run_semiring("""
                edge(a, b). edge(b, a).
                path(X, Y) :- edge(X, Y).
                path(X, Z) :- edge(X, Y), path(Y, Z).
            """, "count", max_rounds=50)

    def test_minplus_converges_on_cycles(self):
        # idempotent semirings are fine with cycles
        eng = run_semiring("""
            edge(a, b) @ 1. edge(b, a) @ 1. edge(b, c) @ 5.
            path(X, Y) :- edge(X, Y).
            path(X, Z) :- edge(X, Y), path(Y, Z).
        """, "minplus")
        self.assertEqual(eng.value("path", ("a", "c")), 6)


class PrologTests(unittest.TestCase):
    PEANO = load("peano.pl")

    def query(self, engine, goal, **kw):
        atom = parse(goal + ".")[0].head
        return engine.query(atom, **kw)

    def test_addition_forward(self):
        engine = prolog.load(self.PEANO)
        answers, truncated = self.query(engine,
                                        "add(s(zero), s(s(zero)), X)")
        self.assertFalse(truncated)
        self.assertEqual([str(a["X"]) for a in answers],
                         ["s(s(s(zero)))"])

    def test_addition_backward_enumerates_splits(self):
        engine = prolog.load(self.PEANO)
        answers, _ = self.query(engine, "add(X, Y, s(s(zero)))")
        self.assertEqual(
            {(str(a["X"]), str(a["Y"])) for a in answers},
            {("zero", "s(s(zero))"), ("s(zero)", "s(zero)"),
             ("s(s(zero))", "zero")})

    def test_depth_bound_reported_on_infinite_enumeration(self):
        engine = prolog.load(self.PEANO)
        answers, truncated = self.query(engine, "nat(X)", depth=10,
                                        max_solutions=100)
        self.assertTrue(answers)          # found some naturals
        self.assertTrue(truncated)        # but the search was cut off

    def test_depth_bound_is_exact(self):
        # each resolution step costs one level, and so does the
        # sub-proof of a negation
        engine = prolog.load("r(a). p(X) :- q(X). q(X) :- r(X)."
                             "s(b). t(X) :- s(X), not r(X)."
                             "w(X) :- s(X), not r(X), u(X)."
                             "u(X) :- v(X). v(X) :- s(X).")
        for goal, need, answer in (("p(X)", 3, "a"), ("t(X)", 4, "b"),
                                   ("w(X)", 6, "b")):
            with self.subTest(goal=goal):
                answers, truncated = self.query(engine, goal, depth=need)
                self.assertEqual(([str(a["X"]) for a in answers], truncated),
                                 ([answer], False))
                self.assertEqual(self.query(engine, goal, depth=need - 1),
                                 ([], True))

    def test_occurs_check(self):
        engine = prolog.load("eq(X, X).")
        answers, truncated = self.query(engine, "eq(Y, s(Y))")
        self.assertEqual(answers, [])
        self.assertFalse(truncated)       # a real failure, not a timeout

    def test_matches_datalog_on_function_free_programs(self):
        text = """
            parent(abe, bob). parent(bob, carl). parent(carl, dee).
            ancestor(X, Y) :- parent(X, Y).
            ancestor(X, Z) :- parent(X, Y), ancestor(Y, Z).
        """
        engine = prolog.load(text)
        answers, _ = self.query(engine, "ancestor(abe, X)",
                                max_solutions=100)
        self.assertEqual({str(a["X"]) for a in answers},
                         {"bob", "carl", "dee"})

    def test_datalog_rejects_function_symbols_with_boundary_error(self):
        with self.assertRaises(SafetyError) as cm:
            run_program(self.PEANO)
        self.assertIn("function symbols", str(cm.exception))
        self.assertIn("prolog.py", str(cm.exception))

    def test_naf_requires_ground_goal(self):
        engine = prolog.load("p(a). q(a). q(b). bad(X) :- not p(X), q(X).")
        with self.assertRaises(DatalogError):
            self.query(engine, "bad(X)")
        # reordered so the positive literal binds X first: sound answer
        engine = prolog.load("p(a). q(a). q(b). ok(X) :- q(X), not p(X).")
        answers, _ = self.query(engine, "ok(X)")
        self.assertEqual({str(a["X"]) for a in answers}, {"b"})

    def test_naf_fails_when_subproof_truncated(self):
        # q is unprovable but its search never terminates; a truncated
        # sub-proof must NOT make `not q` succeed
        engine = prolog.load("q :- q. p :- not q.")
        answers, incomplete = self.query(engine, "p", depth=10)
        self.assertEqual(answers, [])
        self.assertTrue(incomplete)

    def test_solution_cap_reported_and_exact(self):
        engine = prolog.load(self.PEANO)
        answers, incomplete = self.query(engine, "nat(X)", max_solutions=5)
        self.assertEqual(len(answers), 5)
        self.assertTrue(incomplete)


class ContainmentTests(unittest.TestCase):
    """Chandra–Merlin containment and minimisation (lesson 16)."""

    @staticmethod
    def rule(text):
        return containment._parse_query_rule(text)

    def test_minimise_keeps_dropping_until_nothing_more_goes(self):
        rule = self.rule("q(X) :- e(X, Y), e(X, Z), e(X, W).")
        self.assertEqual(len(containment.minimise(rule)), 1)

    def test_containment_direction(self):
        broad = self.rule("q(X) :- e(X, Y).")
        narrow = self.rule("q(X) :- e(X, Y), e(Y, Z).")
        self.assertTrue(containment.contains(broad, narrow))
        self.assertFalse(containment.contains(narrow, broad))

    def test_head_variables_are_pinned(self):
        # the 2-cycle is NOT equivalent to a single edge; without fixing
        # head variables the homomorphism would wrongly exist
        cycle = self.rule("q(X) :- e(X, Y), e(Y, X).")
        single = self.rule("q(X) :- e(X, Y).")
        self.assertTrue(containment.contains(single, cycle))
        self.assertFalse(containment.contains(cycle, single))
        self.assertEqual(len(containment.minimise(cycle)), 2)

    def test_minimisation_of_shipped_examples(self):
        clauses = parse(load("minimise.dl"))
        by_head = {c.head.pred: c for c in clauses if c.body}
        self.assertEqual(len(containment.minimise(by_head["has_edge"])), 1)
        self.assertEqual(len(containment.minimise(by_head["two_hop"])), 2)
        self.assertEqual(len(containment.minimise(by_head["mutual"])), 2)
        self.assertEqual(len(containment.minimise(by_head["triangle"])), 3)

    def test_minimisation_preserves_answers_on_real_data(self):
        # the theorem says "on every database"; check one of them
        facts = "e(a, b).  e(b, c).  e(c, a).  e(a, d)."
        original = "h(X, Y) :- e(X, Y), e(X, Z)."
        rule = self.rule(original)
        reduced = containment.minimise(rule)
        minimised = "h(%s) :- %s." % (
            ", ".join(str(a) for a in rule.head.args),
            ", ".join(str(a) for a in reduced))
        self.assertEqual(run_program(facts + original).rels["h"],
                         run_program(facts + minimised).rels["h"])

    def test_negation_refused(self):
        with self.assertRaises(DatalogError):
            containment.minimise(self.rule("q(X) :- e(X, Y), not e(Y, X)."))

    def test_shipped_programs_are_already_minimal(self):
        for name in ("family.dl", "same-generation.dl",
                     "reachability.dl"):
            for clause in parse(load(name)):
                if clause.body and not any(l.negated for l in clause.body):
                    with self.subTest(program=name, rule=str(clause)):
                        self.assertEqual(len(containment.minimise(clause)),
                                         len(clause.body))


class SemiringHomomorphismTests(unittest.TestCase):
    """Lesson 8: when may provenance be specialised after the fact?"""

    def test_why_to_minplus_is_a_homomorphism(self):
        r = subprocess.run(
            [sys.executable, os.path.join(HERE, "exercises",
                                          "08-homomorphism.py")],
            capture_output=True, text=True, cwd=HERE)
        self.assertEqual(r.returncode, 0, r.stderr)
        self.assertIn("agrees on every fact", r.stdout)

    def test_why_cannot_determine_count(self):
        text = load("two-derivations.dl")
        why = run_semiring(text, "why")
        count = run_semiring(text, "count")
        # identical provenance, different derivation counts: no function
        # of the why-value can be right about both
        self.assertEqual(why.value("p", ("a", "c")),
                         why.value("q", ("a", "c")))
        self.assertEqual(count.value("p", ("a", "c")), 1)
        self.assertEqual(count.value("q", ("a", "c")), 2)


class ChaseTests(unittest.TestCase):
    """chase.py: existential rules, labelled nulls, weak acyclicity."""

    def run_chase(self, text, **kw):
        c = chase.Chase(parse(text), **kw)
        c.run()
        return c

    def test_unknown_variant_is_refused(self):
        with self.assertRaisesRegex(DatalogError, "unknown chase variant"):
            chase.Chase(parse("p(a)."), variant="skolem")

    def test_restricted_chase_reuses_known_witnesses(self):
        c = self.run_chase(load("org-chart.dl"))
        self.assertEqual(c.nulls, 4)
        self.assertEqual(c.rounds, 3)
        # carol's recorded department satisfies the rule: nothing invented
        self.assertEqual({d for e, d in c.rels["works_in"] if e == "carol"},
                         {"sales"})
        alice = [d for e, d in c.rels["works_in"] if e == "alice"]
        self.assertEqual(len(alice), 1)
        self.assertIsInstance(alice[0], chase.Null)

    def test_oblivious_chase_runs_out_of_budget(self):
        with self.assertRaises(chase.ChaseBudget) as cm:
            self.run_chase(load("org-chart.dl"), variant="oblivious",
                           max_nulls=20)
        self.assertIn("not weakly acyclic", str(cm.exception))

    def test_weak_acyclicity_names_the_cycle(self):
        c = chase.Chase(parse(load("ancestors-forever.dl")))
        self.assertEqual(chase.format_cycle(c.cycle),
                         "person[1] =*=> parent[1] -> person[1]")
        # plain Datalog rules are always weakly acyclic
        self.assertIsNone(chase.Chase(parse(load("reachability.dl"))).cycle)

    def test_weakly_acyclic_but_over_budget_says_so(self):
        text = "p(a). p(b). p(c). q(X, Y) :- p(X)."
        with self.assertRaises(chase.ChaseBudget) as cm:
            self.run_chase(text, max_nulls=2)
        self.assertIn("weakly acyclic, so a larger budget", str(cm.exception))
        self.assertEqual(self.run_chase(text).nulls, 3)

    def test_plain_datalog_is_unchanged(self):
        c = self.run_chase(load("reachability.dl"))
        self.assertEqual(c.nulls, 0)
        self.assertEqual(c.rels["path"],
                         run_program(load("reachability.dl")).rels["path"])

    def test_refuses_negation_and_aggregates(self):
        for text in ("p(a). q(X, Y) :- p(X), not r(X). r(b).",
                     "p(a, 1). t(sum(V)) :- p(_, V)."):
            with self.subTest(text=text):
                with self.assertRaises(DatalogError):
                    chase.Chase(parse(text))

    def test_null_numbering_is_stable_across_hash_seeds(self):
        outs = set()
        for seed in ("1", "2", "3"):
            r = subprocess.run(
                [sys.executable, os.path.join(HERE, "chase.py"),
                 os.path.join(HERE, "programs", "org-chart.dl")],
                capture_output=True, text=True,
                env=dict(os.environ, PYTHONHASHSEED=seed))
            outs.add(r.stdout)
        self.assertEqual(len(outs), 1)

    def test_cli_marks_uncertain_answers(self):
        r = subprocess.run(
            [sys.executable, os.path.join(HERE, "chase.py"),
             "-q", "manages(M, D)", os.path.join(HERE, "programs",
                                                 "org-chart.dl")],
            capture_output=True, text=True)
        self.assertEqual(r.returncode, 0, r.stderr)
        self.assertIn("manages(dana, sales).\n", r.stdout)
        self.assertIn("[not certain: mentions a null]", r.stdout)
        self.assertIn("(3 answers, 1 certain)", r.stdout)


class SubsumptionTests(unittest.TestCase):
    ONT = load("family-ontology.dl")

    def test_native_saturation_equals_compiled_datalog(self):
        # same calculus, two evaluators: the fast path must agree with
        # the engine on every ontology, unsatisfiability included
        cases = [
            self.ONT,
            self.ONT + """
                disjoint(cat, dog).
                isa(cat, animal). isa(dog, animal).
                define(catdog, and(cat, dog)).
                define(keeper, and(animal, some(keeps, catdog))).
            """,
        ]
        gen = subprocess.run(
            [sys.executable,
             os.path.join(HERE, "benchmarks", "generate.py"),
             "ontology", "60"], capture_output=True, text=True)
        cases.append(gen.stdout)
        for text in cases:
            slow = subsumption.load(text)
            fast = subsumption.load(text)
            self.assertEqual(slow.classify(fast=False),
                             fast.classify(fast=True))
            self.assertEqual(slow.unsatisfiable(), fast.unsatisfiable())

    def test_disjointness_finds_unsatisfiable_concepts(self):
        ont = subsumption.load(self.ONT + """
            disjoint(cat, dog).
            isa(cat, animal).  isa(dog, animal).
            define(catdog, and(cat, dog)).
            define(keeper_of_catdog, and(animal, some(keeps, catdog))).
        """)
        self.assertEqual(ont.unsatisfiable(),
                         {"catdog", "keeper_of_catdog"})
        self.assertEqual(ont.classify()["catdog"], set())
        self.assertNotIn("catdog", ont.classify()["father"])

    def test_classifier_discovers_subsumptions(self):
        supers = subsumption.load(self.ONT).classify()
        self.assertIn("parent", supers["father"])
        self.assertIn("father", supers["grandfather"])
        self.assertIn("parent", supers["mother"])
        self.assertNotIn("father", supers["mother"])

    def test_direct_subsumers_form_the_hierarchy(self):
        direct = subsumption.load(self.ONT).direct_subsumers()
        self.assertEqual(direct["grandfather"], {"father"})
        self.assertEqual(direct["father"], {"man", "parent"})
        self.assertEqual(direct["person"], set())

    def test_equivalent_definitions_detected(self):
        ont = subsumption.load(self.ONT + """
            define(dad, and(man, some(has_child, person))).
        """)
        self.assertIn(("dad", "father"), ont.equivalences())

    def test_emitted_program_is_plain_datalog(self):
        text = subsumption.load(self.ONT).emit()
        engine = run_program(text)
        self.assertIn(("father", "parent"), engine.rels["subs"])
        self.assertIn(("grandfather", "father"), engine.rels["subs"])

    def test_rejects_rules_and_unknown_statements(self):
        with self.assertRaises(DatalogError):
            subsumption.load("isa(X, Y) :- other(X, Y).")
        with self.assertRaises(DatalogError):
            subsumption.load("frame(man).")
        with self.assertRaisesRegex(DatalogError, "unknown ontology statement"):
            subsumption.load("likes(ann, bob).")      # two args, not disjoint

    def test_a_role_hierarchy(self):
        supers = subsumption.load("""
            subrole(caused_by, linked_to). subrole(linked_to, near).
            define(burn, some(caused_by, fire)).
            define(related, some(linked_to, fire)).
            define(close, some(near, fire)).""").classify()
        self.assertEqual(supers["burn"], {"related", "close"})
        self.assertEqual(supers["related"], {"close"})  # and not back
        self.assertEqual(supers["close"], set())

    def test_a_role_chain(self):
        text = """
            isa(head, some(part_of, femur)). isa(femur, some(part_of, leg)).
            define(of_head, some(site, head)).
            define(of_femur, some(site, femur)).
            define(of_leg, some(site, leg))."""
        self.assertEqual(subsumption.load(text).classify()["of_head"], set())
        supers = subsumption.load(
            text + "chain(site, part_of, site).").classify()
        self.assertEqual(supers["of_head"], {"of_femur", "of_leg"})
        self.assertEqual(supers["of_leg"], set())

    def test_a_transitive_role_is_a_chain(self):
        text = """
            isa(a, some(r, b)). isa(b, some(r, c)). isa(c, some(r, d)).
            define(reaches_d, some(r, d))."""
        self.assertNotIn("reaches_d", subsumption.load(text).classify()["a"])
        supers = subsumption.load(text + "chain(r, r, r).").classify()
        self.assertIn("reaches_d", supers["a"])

    def test_a_chain_to_the_impossible_is_impossible(self):
        ont = subsumption.load("""
            disjoint(x, y). isa(dead, x). isa(dead, y).
            isa(a, some(r, b)). isa(b, some(r, dead)).
            chain(r, r, s).""")
        self.assertEqual(ont.unsatisfiable(), {"dead", "a", "b"})

    def test_role_rules_only_where_there_is_something_to_read(self):
        self.assertEqual(len([r for r in subsumption.load(self.ONT).datalog()
                              if r.body]), 7)
        for text, n in (("subrole(r, s).", 8), ("chain(r, s, t).", 8),
                        ("subrole(r, s). chain(r, s, t).", 9)):
            rules = [r for r in subsumption.load(text).datalog() if r.body]
            self.assertEqual(len(rules), n)

    def test_random_ontologies_both_ways(self):
        """The worklist against the compiled rules."""
        for seed in range(150):
            rng = random.Random(seed)
            c = lambda: rng.choice("abcdefg")
            r = lambda: rng.choice("rst")
            lines = []
            for _ in range(rng.randrange(4, 14)):
                lines.append(rng.choice((
                    lambda: "isa(%s, %s)." % (c(), c()),
                    lambda: "isa(%s, some(%s, %s))." % (c(), r(), c()),
                    lambda: "isa(some(%s, %s), %s)." % (r(), c(), c()),
                    lambda: "isa(and(%s, %s), %s)." % (c(), c(), c()),
                    lambda: "define(%s, and(%s, some(%s, %s)))." % (
                        c(), c(), r(), c()),
                    lambda: "subrole(%s, %s)." % (r(), r()),
                    lambda: "chain(%s, %s, %s)." % (r(), r(), r()),
                    lambda: "disjoint(%s, %s)." % (c(), c())))())
            text = " ".join(lines)
            with self.subTest(text):
                slow, fast = subsumption.load(text), subsumption.load(text)
                self.assertEqual(slow.classify(), fast.classify(fast=True))
                self.assertEqual(slow.unsatisfiable(), fast.unsatisfiable())

    def test_declared_roles_are_recorded(self):
        self.assertEqual(subsumption.load("role(keeps).").roles, {"keeps"})


class SatelliteRefusalTests(unittest.TestCase):
    """Each satellite implements one strategy, and every strategy has a
    boundary.  Refusing at the boundary is correct; refusing without
    saying which boundary was hit is not."""

    def test_tabling_refuses_unstratified_negation_and_names_slg(self):
        with self.assertRaises(StratificationError) as cm:
            TabledEngine(parse("p(a). q(X) :- p(X), not r(X). "
                               "r(X) :- p(X), not q(X)."))
        msg = str(cm.exception)
        self.assertIn("SLG", msg)
        self.assertIn("well-founded", msg)
        self.assertTrue(cm.exception.cycle)

    def test_tabling_completes_a_lower_stratum_before_negating(self):
        # not reach(X) may only read a finished table: reach is
        # recursive, so a half-grown table would wrongly admit c
        text = ("e(a, b). e(b, c). node(a). node(b). node(c). node(d). "
                "reach(a). reach(Y) :- reach(X), e(X, Y). "
                "unreached(X) :- node(X), not reach(X).")
        engine = TabledEngine(parse(text))
        self.assertEqual(engine.query(query_atom("unreached(X)")), {("d",)})
        self.assertIn(("reach", ("c",)), engine.complete)

    def test_tabled_engines_fold_like_the_base_engine(self):
        # every shipped program with an aggregate, every derived
        # relation, free and with its first argument bound
        from tiny_datalog.core import Const, split_constraints
        for name in ("employment.dl", "employment-bitemporal.dl",
                     "kg-sameas.dl", "spending.dl"):
            text = load(name)
            reference = run_program(text)
            clauses = split_constraints(parse(text))[0]
            tabled, slg = TabledEngine(clauses), SLGEngine(clauses)
            for pred, arity in reference.program.arity.items():
                tups = reference.rels.get(pred, set())
                free = tuple(Var("X%d" % j) for j in range(arity))
                atoms = [Atom(pred, free)] + [
                    Atom(pred, (Const(t[0]),) + free[1:])
                    for t in sorted(tups, key=_sort_key)[:3]]
                for atom in atoms:
                    with self.subTest(program=name, query=str(atom)):
                        expected = set(match_answers(atom, tups))
                        self.assertEqual(tabled.query(atom), expected)
                        self.assertEqual(slg.query(atom), (expected, set()))

    def test_tabling_refuses_aggregation_through_recursion(self):
        # by the program's own names, not the auxiliary table's
        with self.assertRaises(StratificationError) as cm:
            TabledEngine(parse("e(a, 1). c(X, sum(V)) :- e(X, V)."
                               "e(X, V) :- c(X, V)."))
        self.assertNotIn("#", str(cm.exception))

    def test_tabling_refuses_retraction_and_names_the_right_module(self):
        with self.assertRaises(DatalogError) as cm:
            TabledEngine(parse("p(a). p(a)~."))
        self.assertIn("incremental.py", str(cm.exception))

    def test_semiring_refuses_negation(self):
        with self.assertRaises(DatalogError) as cm:
            run_semiring("p(a). q(X) :- p(X), not r(X).", "count")
        msg = str(cm.exception)
        self.assertIn("positive", msg)
        self.assertIn("not r(X)", msg)

    def test_semiring_refuses_head_aggregation_with_the_reason(self):
        with self.assertRaises(DatalogError) as cm:
            run_semiring("p(a, 1). t(sum(X)) :- p(K, X).", "count")
        self.assertIn("semiring already IS the aggregation",
                      str(cm.exception))

    def test_unknown_semiring_lists_the_real_ones(self):
        # the CLI is guarded by argparse choices; this is the library path
        with self.assertRaises(DatalogError) as cm:
            run_semiring("p(a).", "tropical")
        msg = str(cm.exception)
        self.assertIn("tropical", msg)
        for name in ("bool", "count", "minplus", "viterbi", "why"):
            self.assertIn(name, msg)

    def test_semiring_divergence_is_reported_not_hung(self):
        with self.assertRaises(DatalogError) as cm:
            run_semiring("e(a, b). e(b, a). "
                         "r(X, Y) :- e(X, Y). r(X, Z) :- e(X, Y), r(Y, Z).",
                         "count", 5)
        msg = str(cm.exception)
        self.assertIn("no fixpoint", msg)
        self.assertIn("5", msg)          # the budget that was exhausted

    def test_stable_model_search_reports_its_own_limit(self):
        clauses = parse("\n".join("p(c%d)." % i for i in range(30))
                        + "\nq(X) :- p(X), not r(X). r(X) :- p(X), not q(X).")
        with self.assertRaises(DatalogError) as cm:
            stable_models(clauses, limit_models=8)
        msg = str(cm.exception)
        self.assertIn("limited to 8 models", msg)
        self.assertIn("60", msg)         # what this program actually grounds to
        with self.assertRaises(DatalogError) as cm:
            stable_models(clauses, exhaustive=True)
        msg = str(cm.exception)
        self.assertIn("limited to 16 candidate atoms", msg)
        self.assertIn("60", msg)

    def test_semantics_refuses_aggregation(self):
        with self.assertRaises(DatalogError) as cm:
            stable_models(parse("p(a, 1). t(sum(X)) :- p(K, X)."))
        self.assertIn("aggregates", str(cm.exception))

    def test_incremental_refuses_a_rule_where_a_fact_belongs(self):
        with self.assertRaises(DatalogError) as cm:
            IncrementalEngine("p(a).").insert("q(X) :- p(X).")
        self.assertIn("facts only", str(cm.exception))

    def test_incremental_refuses_to_delete_a_derived_fact(self):
        with self.assertRaises(DatalogError) as cm:
            IncrementalEngine("p(a). q(X) :- p(X).").delete("q(a).")
        msg = str(cm.exception)
        self.assertIn("base facts", msg)
        self.assertIn("q(a)", msg)

    def test_subsumption_names_the_statements_it_understands(self):
        with self.assertRaises(DatalogError) as cm:
            subsumption.load("p(a).")
        msg = str(cm.exception)
        self.assertIn("isa", msg)
        self.assertIn("define", msg)

    def test_prolog_and_the_classifier_refuse_retractions(self):
        for load_text, text in ((prolog.load, "p(a)~."),
                                (subsumption.load, "isa(cat, animal)~.")):
            with self.assertRaisesRegex(DatalogError, "retraction"):
                load_text(text)


class SemiringSemanticsReviewFixTests(unittest.TestCase):
    """Regressions from the adversarial review — semiring and model semantics: retractions, weights, divergence messages."""

    PATH = ("p(X, Y) :- e(X, Y).\n"
            "p(X, Z) :- p(X, Y), e(Y, Z).\n")

    def test_retraction_rejected_by_model_semantics(self):
        # `q~.` used to be read as the fact q, making p false
        clauses = parse("q~. p :- not q.")
        for f in (stable_models, well_founded):
            with self.assertRaisesRegex(SafetyError, "update, not a statement"):
                f(clauses)

    def test_retraction_rejected_by_semiring(self):
        with self.assertRaisesRegex(SafetyError, "update, not a statement"):
            run_semiring("e(a, b). e(b, c)~. p(X, Y) :- e(X, Y).", "count")

    def test_count_ignores_weights_and_repeats(self):
        # a fact counts once however written; so does a repeated rule
        for text in ("e(a, b). e(a, b).",
                     "e(a, b). e(a, b) @ 5.",
                     "e(a, b). p(X, Y) :- e(X, Y)."):
            eng = run_semiring(text + " p(X, Y) :- e(X, Y).", "count")
            self.assertEqual(eng.value("p", ("a", "b")), 1, text)

    def test_minplus_still_combines_parallel_edges(self):
        eng = run_semiring("e(a, b) @ 3. e(a, b) @ 2. e(a, b) @ 3."
                           " p(X, Y) :- e(X, Y).", "minplus")
        self.assertEqual(eng.value("p", ("a", "b")), 2)

    def test_viterbi_rejects_weights_outside_unit_interval(self):
        for w in ("-0.5", "2"):
            with self.assertRaisesRegex(DatalogError, r"\[0, 1\]"):
                run_semiring("e(a, b) @ %s. p(X, Y) :- e(X, Y)." % w,
                             "viterbi")

    def test_negative_cycle_named_not_blamed_on_budget(self):
        with self.assertRaises(DatalogError) as cm:
            run_semiring("e(a, b) @ -1. e(b, a) @ -1.\n" + self.PATH,
                         "minplus")
        self.assertIn("negative-cost cycle", str(cm.exception))
        self.assertNotIn("--max-rounds", str(cm.exception))

    def test_count_cycle_divergence_names_the_reason(self):
        with self.assertRaises(DatalogError) as cm:
            run_semiring("e(a, b). e(b, a).\n" + self.PATH, "count")
        self.assertIn("infinitely many", str(cm.exception))
        self.assertNotIn("--max-rounds", str(cm.exception))

    def test_small_budget_still_suggests_max_rounds(self):
        chain = "".join("e(n%d, n%d). " % (i, i + 1) for i in range(10))
        with self.assertRaisesRegex(DatalogError, "--max-rounds"):
            run_semiring(chain + self.PATH, "bool", max_rounds=3)

    def test_max_rounds_must_be_positive(self):
        with self.assertRaisesRegex(DatalogError, "at least 1"):
            run_semiring("e(a, b).", "bool", max_rounds=0)
        r = subprocess.run(
            [sys.executable, "semiring.py", "--max-rounds", "0",
             "programs/routes.dl"], capture_output=True, text=True, cwd=HERE)
        self.assertEqual(r.returncode, 2)
        self.assertIn("must be at least 1", r.stderr)

    def test_usage_names_the_real_command(self):
        import contextlib, io
        from tiny_datalog.semiring import main
        out = io.StringIO()
        old = sys.argv[0]
        sys.argv[0] = "/usr/bin/tiny-datalog-semiring"
        try:
            with contextlib.redirect_stdout(out), self.assertRaises(SystemExit):
                main(["-h"])
        finally:
            sys.argv[0] = old
        self.assertIn("usage: tiny-datalog-semiring", out.getvalue())


class SatelliteReviewFixTests(unittest.TestCase):
    """Regressions from the adversarial review — incremental, prolog and tabling edge cases."""

    GRAPH = ("e(a,b). e(b,c). p(X,Y) :- e(X,Y). "
             "p(X,Z) :- p(X,Y), e(Y,Z).")

    @staticmethod
    def prove(text, goal, **kw):
        return prolog.load(text).query(parse_goal(goal), **kw)

    def test_prolog_renamed_variables_cannot_collide_with_user_ones(self):
        # clause variables used to be renamed _R<n>_<name>, which a user
        # can also write: the clash caused a spurious occurs-check failure
        answers, incomplete = self.prove("p(f(X), X).", "p(_R1_X, Y)")
        self.assertEqual(len(answers), 1)
        self.assertFalse(incomplete)
        self.assertEqual(str(answers[0]["_R1_X"]),
                         "f(%s)" % answers[0]["Y"])

    def test_prolog_answers_hide_anonymous_but_show_shared_variables(self):
        answers, _ = self.prove("p(a, b).", "p(A, _)")
        self.assertEqual([sorted(a) for a in answers], [["A"]])
        # a renamed clause variable is not anonymous: printing it as `_`
        # would hide that A's argument and Y are the same variable
        answers, _ = self.prove("q(f(X), X).", "q(A, Y)")
        self.assertNotEqual(str(answers[0]["Y"]), "_")
        self.assertEqual(str(answers[0]["A"]), "f(%s)" % answers[0]["Y"])

    def test_prolog_max_solutions_must_be_positive(self):
        # 0 used to answer "false, and complete" without searching
        with self.assertRaises(DatalogError):
            self.prove("p(a).", "p(X)", max_solutions=0)
        result = run_cli(
            "prolog.py", os.path.join(HERE, "programs", "peano.pl"),
            "-q", "nat(X)", "--max-solutions", "0")
        self.assertEqual(result.returncode, 2)
        self.assertIn("at least 1", result.stderr)

    def test_prolog_answers_deduped_on_terms_not_their_printing(self):
        # these two different terms print identically as f("A", "B")
        answers, _ = self.prove("""p(f("A", "B")). p(f('A", "B')).""",
                                "p(X)")
        self.assertEqual(len(answers), 2)

    def test_prolog_step_budget_stops_exponential_search(self):
        # depth 100 with two clauses per goal is ~2^100 branches; the
        # step budget ends it quickly and reports it as truncated
        engine = prolog.load("p :- p. p :- p.")
        answers, incomplete = engine.query(parse_goal("p"), max_steps=1000)
        self.assertEqual(answers, [])
        self.assertTrue(incomplete)
        self.assertEqual(engine.steps, 1000)

    def test_prolog_negation_of_proved_goal_is_complete_failure(self):
        # loop is proved (by its second clause), so `not loop` fails for
        # good — even though the search for other proofs of loop was cut
        answers, incomplete = self.prove(
            "loop :- loop. loop. r :- not loop.", "r")
        self.assertEqual(answers, [])
        self.assertFalse(incomplete)

    def test_incremental_apply_is_all_or_nothing(self):
        for strategy in ("dred", "bf"):
            with self.subTest(strategy=strategy):
                inc = IncrementalEngine(self.GRAPH)
                before = {p: set(ts) for p, ts in inc.rels.items()}
                with self.assertRaises(DatalogError):
                    inc.apply("e(a,b)~. e(x,y,z).", strategy)
                self.assertEqual(inc.rels, before)
                self.assertIn(("e", ("a", "b")), inc.base)

    def test_incremental_rejects_weights_and_unknown_strategies(self):
        with self.assertRaises(DatalogError):
            IncrementalEngine("e(a,b) @ 0.5. p(X,Y) :- e(X,Y).")
        inc = IncrementalEngine(self.GRAPH)
        with self.assertRaises(DatalogError):
            inc.delete("e(a,b).", strategy="BF")
        with self.assertRaises(DatalogError):
            inc.apply("e(a,b)~.", strategy="BF")
        self.assertIn(("a", "b"), inc.rels["e"])

    def test_incremental_new_predicate_keeps_its_first_arity(self):
        inc = IncrementalEngine(self.GRAPH)
        inc.insert("q(a).")
        with self.assertRaises(DatalogError):
            inc.insert("q(a, b).")
        self.assertEqual(inc.rels["q"], {("a",)})

    def test_cli_usage_names_the_command_actually_run(self):
        # no hard-coded prog=, so a console script shows its own name
        import contextlib
        import io
        from tiny_datalog import incremental, tabling
        for module in (incremental, prolog, tabling):
            with self.subTest(module=module.__name__):
                out, argv0 = io.StringIO(), sys.argv[0]
                sys.argv[0] = "/usr/bin/tiny-datalog-xyz"
                try:
                    with contextlib.redirect_stdout(out), \
                            self.assertRaises(SystemExit):
                        module.main(["-h"])
                finally:
                    sys.argv[0] = argv0
                self.assertTrue(out.getvalue().startswith(
                    "usage: tiny-datalog-xyz"))


class ClassifierReviewFixTests(unittest.TestCase):
    """Regressions from the adversarial review — subsumption and containment edge cases, README example."""

    def _cli(self, module, text, *extra):
        with tempfile.NamedTemporaryFile("w", suffix=".dl",
                                         delete=False) as fh:
            fh.write(text)
        self.addCleanup(os.remove, fh.name)
        return subprocess.run(
            [sys.executable, "-m", "tiny_datalog." + module, fh.name]
            + list(extra), capture_output=True, text=True, cwd=HERE)

    def test_minimise_refuses_aggregate_rules(self):
        # Dropping pay(P, B) looks harmless under set semantics, but it
        # changes a sum — and here would leave the rule unsafe besides.
        rule = parse("total(P, sum(A)) :- pay(P, A), pay(P, B).")[0]
        with self.assertRaisesRegex(DatalogError, "aggregation"):
            containment.minimise(rule)
        r = self._cli("containment", "pay(ann, 10). pay(ann, 20).\n"
                      "total(P, sum(A)) :- pay(P, A), pay(P, B).\n")
        self.assertEqual(r.returncode, 0, r.stderr)
        self.assertIn("skipped: aggregation", r.stdout)
        self.assertNotIn("minimises to", r.stdout)

    def test_contains_refuses_aggregate_queries(self):
        a = parse("q(X, sum(A)) :- p(X, A).")[0]
        b = parse("q(Y, sum(B)) :- p(Y, B).")[0]
        with self.assertRaisesRegex(DatalogError, "aggregation"):
            containment.contains(a, b)
        # refused even when the head arities differ
        c = parse("q(X) :- p(X, A).")[0]
        with self.assertRaisesRegex(DatalogError, "aggregation"):
            containment.contains(c, a)

    def test_fresh_names_cannot_collide_with_user_concepts(self):
        # A user concept gen_1 used to merge with normalisation's first
        # fresh name, proving the unsound a ⊑ q.
        with self.assertRaisesRegex(DatalogError, "gen_"):
            subsumption.load("isa(a, some(r, and(b, c))).\n"
                             "define(q, some(r, gen_1)).")

    def test_query_reports_unsatisfiable_like_full_classification(self):
        text = ("disjoint(cat, dog). define(catdog, and(cat, dog)).\n"
                "isa(x, catdog).\n")
        for extra in ([], ["--fast"]):
            r = self._cli("subsumption", text, "-q", "catdog", "-q", "x",
                          "-q", "cat", *extra)
            self.assertEqual(r.returncode, 0, r.stderr)
            self.assertIn("catdog  ⊑  ⊥   (unsatisfiable)", r.stdout)
            self.assertIn("x  ⊑  ⊥   (unsatisfiable)", r.stdout)
            self.assertIn("cat  ⊑  (none)", r.stdout)

    def test_readme_library_example_prints_derivations(self):
        with open(os.path.join(HERE, "README.md")) as fh:
            readme = fh.read()
        snippet = re.search(r"```python\n(from tiny_datalog import "
                            r"run_program, explain\n.*?)```",
                            readme, re.S).group(1)
        r = subprocess.run(
            [sys.executable, "-c", snippet], capture_output=True, text=True,
            cwd=os.path.join(HERE, "programs"),
            env=dict(os.environ, PYTHONPATH=HERE))
        self.assertEqual(r.returncode, 0, r.stderr)
        self.assertIn("exposed(", r.stdout)
        self.assertIn("(base fact)", r.stdout)

    def test_cli_usage_names_the_real_program(self):
        # argparse takes the name from argv[0], so the installed console
        # scripts (tiny-datalog-subsumption, ...) show their own names.
        import contextlib
        import io
        from unittest import mock
        for module in (subsumption, containment):
            out = io.StringIO()
            with mock.patch.object(sys, "argv", ["tiny-datalog-x"]), \
                    contextlib.redirect_stdout(out), \
                    self.assertRaises(SystemExit):
                module.main(["-h"])
            self.assertTrue(out.getvalue().startswith(
                "usage: tiny-datalog-x"), out.getvalue())
