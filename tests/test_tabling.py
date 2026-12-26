"""The tabled engines: tabling.py, slg.py, tablespace.py and lattice.py."""

import os
import subprocess
import sys
import unittest

from tiny_datalog.datalog import (
    DatalogError, match_answers, parse, run_program, SafetyError,
    StratificationError)
from tiny_datalog.magic import magic_query
from tiny_datalog.semantics import well_founded
from tiny_datalog.slg import SLGEngine
from tiny_datalog.tabling import TabledEngine
from tests.helpers import HERE, _run_datalog_cli, load, query_atom


class TablingTests(unittest.TestCase):
    def test_the_table_space_is_kept_between_queries(self):
        engine = TabledEngine(parse(load("reachability.dl")))
        engine.query(query_atom("path(n5, X)"))
        engine.query(query_atom("path(n3, X)"))
        self.assertEqual(len(engine.tables), 16)
        # a query its tables already answer takes no round at all
        self.assertEqual(len(engine.query(query_atom("path(n5, X)"))), 3)
        self.assertEqual(engine.rounds, 0)
        engine = TabledEngine(parse("n(a). n(1). t(sum(X)) :- n(X)."))
        with self.assertRaises(DatalogError):
            engine.query(query_atom("t(X)"))
        self.assertEqual(engine.tables, {})

    def test_answers_a_negation_adds_count_as_growth(self):
        # m reads r(c) while it is still empty; then n's `not p(b, b)`
        # completes stratum 0, filling r(c), in a nested fixpoint.  The
        # round must see that growth and run m again (found by the
        # answer-subsumption fuzz test, which once got no answer here)
        engine = TabledEngine(parse(
            "p(b, b). r(c). r(b). m(X, X) :- p(X, X), r(c). "
            "m(X, X) :- n(V, X), X <= V. n(Y, Y) :- r(Y), not p(Y, Y). "
            "n(V, X) :- m(V, X). t1(Y) :- m(Y, b)."))
        self.assertEqual(engine.query(query_atom("t1(X)")), {("b",)})

    def test_apply_rebuilds_what_reads_a_changed_fact(self):
        for make in (TabledEngine, SLGEngine):
            with self.subTest(engine=make.__name__):
                engine = make(parse(
                    "r(a). r(b). q(b). p(X) :- r(X), not q(X). s(X) :- r(X)."
                    "t(X) :- p(X)."))
                ask = lambda q: (lambda found: found[0] if make is SLGEngine
                                 else found)(engine.query(query_atom(q)))
                self.assertEqual(ask("t(X)"), {("a",)})
                ask("s(X)")
                # a new fact removes an answer, through `not`: q(a)'s
                # table and the two that read it, p(X) and t(X), are
                # rebuilt; s(X), r(X) and q(b) are not reached
                self.assertEqual(engine.apply("q(a)."), (3, 0))
                self.assertEqual(ask("t(X)"), set())
                self.assertEqual(ask("s(X)"), {("a",), ("b",)})
                self.assertEqual(engine.apply("q(a)~."), (3, 0))
                # r(c) and q(c) cancel out in p(X): r(X), s(X) and p(X)
                # are rebuilt, p(X) comes out as it was, and t(X) above
                # it is kept, not rebuilt
                self.assertEqual(engine.apply("r(c). q(c)."), (3, 1))
                self.assertEqual(ask("t(X)"), {("a",)})
                self.assertEqual(ask("s(X)"), {("a",), ("b",), ("c",)})
                # retracting what is not there, adding what is: no change
                self.assertEqual(engine.apply("q(d)~. r(a)."), (0, 0))
                with self.assertRaisesRegex(DatalogError, "facts"):
                    engine.apply("t(X) :- r(X).")
                with self.assertRaisesRegex(SafetyError, "arity"):
                    engine.apply("r(d). r(d, e).")    # checked whole first
                self.assertEqual(ask("r(X)"), {("a",), ("b",), ("c",)})

    def test_apply_stops_at_a_table_that_comes_out_unchanged(self):
        # path(n3, X) already reached n9 and n10, so above it nothing is
        # rebuilt: lesson 15's example
        for make in (TabledEngine, SLGEngine):
            with self.subTest(engine=make.__name__):
                engine = make(parse(load("reachability.dl")))
                engine.query(query_atom("path(n1, X)"))
                self.assertEqual(engine.apply("edge(n8, n9)."), (7, 2))

    def test_cli_applies_updates_between_queries(self):
        code, out, _ = _run_datalog_cli(
            self, load("reachability.dl"), "-q", "path(n5, X)",
            "-u", "edge(n8, n9).", "-q", "path(n5, X)", tool="tabling")
        self.assertEqual(code, 0)
        self.assertIn("% update edge(n8, n9).   (5 tables rebuilt, "
                      "0 unchanged, 3 untouched)\n?- path(n5, X)", out)
        self.assertIn("   path(n5, n10).", out)

    def test_lazy_apply_rebuilds_only_what_a_query_reads(self):
        for make in (TabledEngine, SLGEngine):
            with self.subTest(engine=make.__name__):
                engine = make(parse(load("reachability.dl")))
                engine.query(query_atom("path(n1, X)"))
                self.assertEqual(engine.apply("edge(n8, n9).", lazy=True),
                                 (0, 0))
                self.assertEqual((len(engine.old), len(engine.tables)),
                                 (9, 11))
                # path(n8, X) reads two of the nine; the rest stay stale
                engine.query(query_atom("path(n8, X)"))
                self.assertEqual(len(engine.old), 7)
                engine.query(query_atom("path(n1, X)"))
                # in all, what eager apply does at once, early stop too
                self.assertEqual(engine.repairs,
                                 {"rebuilt": 7, "unchanged": 2})
                self.assertEqual(engine.old, {})

    def test_lazy_apply_rebuilds_a_stale_table_given_a_fact(self):
        # p(X) is stale, and q comes back as it was, so p(X) would be
        # put back unrebuilt, but for the fact of its own that arrived
        # while it was stale
        for make in (TabledEngine, SLGEngine):
            with self.subTest(engine=make.__name__):
                engine = make(parse("q(a). p(X) :- q(X)."))
                engine.query(query_atom("p(X)"))
                for script in ("q(b).", "q(b)~.", "p(z)."):
                    engine.apply(script, lazy=True)
                found = engine.query(query_atom("p(X)"))
                if make is SLGEngine:
                    found = found[0]
                self.assertEqual(found, {("a",), ("z",)})

    def test_cli_rebuilds_lazily_on_demand(self):
        code, out, _ = _run_datalog_cli(
            self, load("reachability.dl"), "--lazy", "-q", "path(n1, X)",
            "-u", "edge(n8, n9).", "-q", "path(n8, X)", tool="tabling")
        self.assertEqual(code, 0)
        self.assertIn("% update edge(n8, n9).   (9 tables stale, 11 live)",
                      out)
        self.assertIn("% rebuilt on demand: 2 tables, 0 unchanged; "
                      "7 still stale", out)

    def test_explain_reads_derivations_off_the_tables(self):
        via = ("[via arrive(To, min(Arr)) :- arrive(From, T), "
               "leg(From, To, Dep, Arr), T <= Dep.]")
        for make in (TabledEngine, SLGEngine):
            with self.subTest(engine=make.__name__):
                engine = make(parse(load("earliest.dl")))
                self.assertEqual(engine.explain(query_atom(
                    "arrive(rome, T)")), [
                    "arrive(rome, 18)   " + via,
                    "  arrive(lyon, 14)   " + via,
                    "    arrive(paris, 11)   " + via,
                    "      arrive(london, 7)   [via arrive(City, min(T)) "
                    ":- start(City, T).]",
                    "        start(london, 7)   (base fact)",
                    "      leg(london, paris, 9, 11)   (base fact)",
                    "      7 <= 9   (comparison)",
                    "    leg(paris, lyon, 12, 14)   (base fact)",
                    "    11 <= 12   (comparison)",
                    "  leg(lyon, rome, 14, 18)   (base fact)",
                    "  14 <= 14   (comparison)"])
                # after an update, the rebuilt tables explain themselves
                engine.apply("leg(lyon, rome, 14, 18)~.")
                self.assertEqual(engine.explain(query_atom(
                    "arrive(rome, T)"))[-2:], [
                        "  leg(lyon, rome, 17, 19)   (base fact)",
                        "  14 <= 17   (comparison)"])
                engine = make(parse(
                    "charge(ann, 50). charge(ann, 20). charge(bob, 5). "
                    "total(P, sum(A)) :- charge(P, A). "
                    "big(P) :- total(P, T), T > 30."))
                self.assertEqual(engine.explain(query_atom("big(X)")), [
                    "big(ann)   [via big(P) :- total(P, T), T > 30.]",
                    "  total(ann, 70)   [via total(P, sum(A)) :- "
                    "charge(P, A).]",
                    "    = sum over 2 body solutions of A: [20, 50]",
                    "  70 > 30   (comparison)"])
        # win(n1) is true only once simplification finds win(n2) false;
        # an undefined answer shows a derivation under its condition
        engine = SLGEngine(parse(
            "move(n0, n1). move(n1, n2). move(n2, n0). move(n0, sink). "
            "move(a, b). move(b, a). win(X) :- move(X, Y), not win(Y)."))
        self.assertEqual(engine.explain(query_atom("win(n1)")), [
            "win(n1)   [via win(X) :- move(X, Y), not win(Y).]",
            "  move(n1, n2)   (base fact)",
            "  not win(n2)   (no such answer)"])
        self.assertEqual(engine.explain(query_atom("win(a)")), [
            "win(a)   [via win(X) :- move(X, Y), not win(Y).]   undefined",
            "  move(a, b)   (base fact)",
            "  not win(b)   (undefined)"])
        self.assertEqual(engine.explain(query_atom("win(n2)")), [])

    def test_explain_names_a_bettered_premise(self):
        # slg.py finds cardiff's 20 before its 30, and dover's width
        # through it: still a derivation, of a value derived
        engine = SLGEngine(parse(load("widest.dl")))
        lines = engine.explain(query_atom("wide(exeter, B)"))
        self.assertTrue(lines[0].startswith("wide(exeter, 20)"))
        self.assertIn("(since bettered: wide(dover, 30))", lines[1])

    def test_cli_explains(self):
        for tool in ("tabling", "slg"):
            code, out, _ = _run_datalog_cli(
                self, "e(a, b). p(X, Y) :- e(X, Y).", "-e", "p(a, Y)",
                "-e", "p(b, Y)", tool=tool)
            self.assertEqual(code, 0)
            self.assertIn("?- explain p(a, Y)\n   p(a, b)   [via p(X, Y) :- "
                          "e(X, Y).]\n     e(a, b)   (base fact)\n"
                          "?- explain p(b, Y)\n   (no answers)\n", out)

    def test_cli_checks_constraints(self):
        code, out, _ = _run_datalog_cli(
            self, "e(a, b). e(b, a). p(X, Y) :- e(X, Y)."
            "p(X, Z) :- p(X, Y), e(Y, Z). :- p(X, X).",
            "-q", "p(a, Y)", tool="tabling")
        self.assertEqual(code, 3)
        self.assertIn("constraint violated: :- p(X, X).\n   p(a, a)\n"
                      "   p(b, b)\n   (2 counterexamples)", out)

    def test_left_recursion_terminates(self):
        engine = TabledEngine(parse(load("left-recursive.dl")))
        answers = engine.query(query_atom("ancestor(abe, X)"))
        self.assertEqual({a[1] for a in answers},
                         {"ann", "bob", "carl", "dee"})

    def test_bound_query_tables_are_the_magic_set(self):
        engine = TabledEngine(parse(load("reachability.dl")))
        engine.query(query_atom("path(n5, X)"))
        path_tables = {key[1][0] for key in engine.tables
                       if key[0] == "path"}
        # only subgoals reachable from n5 — never n1..n4 or the n9 branch
        self.assertEqual(path_tables, {"n5", "n6", "n7", "n8"})

    @staticmethod
    def queens(n):
        return subprocess.run(
            [sys.executable, os.path.join(HERE, "benchmarks", "generate.py"),
             "queens", str(n)], capture_output=True, text=True,
            check=True).stdout

    def test_queens_counts_agree_across_strategies(self):
        # lesson 15: the known solution counts, three evaluators
        for n, count in ((2, 0), (3, 0), (4, 2), (5, 10), (6, 4)):
            with self.subTest(n=n):
                text = self.queens(n)
                q = query_atom("queens%d(%s)" % (
                    n, ", ".join("X%d" % i for i in range(n))))
                tabled = TabledEngine(parse(text)).query(q)
                self.assertEqual(len(tabled), count)
                self.assertEqual(magic_query(parse(text), q)[1], tabled)
                self.assertEqual(set(run_program(text).rels.get(
                    q.pred, ())), tabled)

    def test_shipped_queens_program_is_the_generators(self):
        self.assertEqual(load("queens.dl"), self.queens(8))
        engine = TabledEngine(parse(load("queens.dl")))
        answers = engine.query(query_atom(
            "queens8(r0, X1, X2, X3, X4, X5, X6, X7)"))
        self.assertEqual(len(answers), 4)
        self.assertEqual(len(engine.tables), 1220)   # as lesson 15 quotes

    def test_stratified_negation(self):
        engine = TabledEngine(parse(load("tweety.dl")))
        self.assertEqual(engine.query(query_atom("flies(X)")), {("tweety",)})

    def test_a_proof_from_the_tables_is_the_same_data(self):
        text = load("family.dl")
        goal, bottom_up = query_atom("ancestor(abe, X)"), run_program(text)
        for make in (TabledEngine, SLGEngine):
            proofs = make(parse(text)).proof(goal)
            self.assertEqual({(s[0].pred, s[0].args) for s in proofs},
                             {("ancestor", t) for t in match_answers(
                                 goal, bottom_up.rels["ancestor"])})
            for steps in proofs:
                by_fact = {(s.pred, s.args) for s in steps}
                for s in steps:
                    self.assertEqual(s.status, "true")
                    self.assertIn(s.args, bottom_up.rels[s.pred])
                    self.assertLessEqual({(p.pred, p.args)
                                          for p in s.premises}, by_fact)
        # what only the tables can say
        ((win, *_rest),) = SLGEngine(parse(load("win.dl"))).proof(
            query_atom("win(a)"))
        self.assertEqual((win.status, win.premises[1].kind),
                         ("undefined", "undefined"))
        (steps,) = SLGEngine(parse(load("widest.dl"))).proof(
            query_atom("wide(exeter, B)"))
        self.assertIn(("bettered", (("wide", ("dover", 30)),)),
                      [(s.status, s.bettered_by) for s in steps])


class SLGTests(unittest.TestCase):
    """SLG resolution: the well-founded model, top-down.  Each test pins
    one of the three ideas Lesson 15 names."""

    @staticmethod
    def wfs(text, atom):
        """The well-founded answers to a query, from semantics.py."""
        true, undefined = well_founded(parse(text))
        pick = lambda atoms: set(match_answers(
            atom, {a for p, a in atoms if p == atom.pred}))
        return pick(true), pick(undefined)

    def test_win_is_undefined_with_its_condition(self):
        engine = SLGEngine(parse(load("win.dl")))
        q = query_atom("win(X)")
        self.assertEqual(engine.query(q), (set(), {("a",), ("b",)}))
        # the residual condition says why: each waits on the other
        self.assertEqual(engine.tables[("win", ("a",))][("a",)],
                         {frozenset({("-", ("win", ("b",)))})})
        self.assertGreater(engine.stats["delays"], 0)

    def test_cafe_paradox_matches_the_well_founded_model(self):
        text = load("cafe-paradox.dl")
        engine = SLGEngine(parse(text))
        for q in ("eats_in_cafe(X)", "eats_at_home(X)",
                  "household_cooks(X)", "eats_in_cafe(bob)"):
            with self.subTest(query=q):
                atom = query_atom(q)
                self.assertEqual(engine.query(atom), self.wfs(text, atom))

    def test_left_recursion_without_rounds(self):
        # suspend and resume: each answer reaches each consumer once,
        # so no table is re-solved the way tabling.py's rounds do
        engine = SLGEngine(parse(load("left-recursive.dl")))
        true, undefined = engine.query(query_atom("ancestor(abe, X)"))
        self.assertEqual({a[1] for a in true}, {"ann", "bob", "carl", "dee"})
        self.assertEqual(undefined, set())
        self.assertEqual(engine.stats["delays"], 0)

    def test_tables_match_tabling_on_stratified_programs(self):
        for name, q in (("reachability.dl", "path(n5, X)"),
                        ("tweety.dl", "flies(X)"),
                        ("family.dl", "ancestor(abe, X)")):
            with self.subTest(program=name):
                clauses = parse(load(name))
                tabled = TabledEngine(clauses)
                slg = SLGEngine(clauses)
                atom = query_atom(q)
                self.assertEqual(slg.query(atom), (tabled.query(atom), set()))
                self.assertEqual(set(slg.tables), set(tabled.tables))

    def test_queens_counts(self):
        for n, count in ((4, 2), (5, 10)):
            with self.subTest(n=n):
                q = query_atom("queens%d(%s)" % (
                    n, ", ".join("X%d" % i for i in range(n))))
                true, undefined = SLGEngine(parse(
                    TablingTests.queens(n))).query(q)
                self.assertEqual((len(true), undefined), (count, set()))

    def test_a_true_answer_settles_not_without_waiting(self):
        # t(a) is proved while its component is still open; `not t(a)`
        # fails on the spot rather than being delayed
        engine = SLGEngine(parse("b(a). t(a) :- b(a). t(a) :- s(a). "
                                 "s(a) :- not t(a). s(a) :- s(a)."))
        self.assertEqual(engine.query(query_atom("s(a)")), (set(), set()))
        self.assertEqual(engine.stats["delays"], 0)

    def test_simplification_settles_a_delayed_negation(self):
        # not q(a) is delayed (p and q call each other), then struck out
        # when the component completes with no answer for q(a): q needs
        # an f fact, and there is none
        text = ("e(a). f(b). p(X) :- e(X), not q(X). "
                "q(X) :- p(X), f(X).")
        engine = SLGEngine(parse(text))
        atom = query_atom("p(X)")
        self.assertEqual(engine.query(atom), ({("a",)}, set()))
        self.assertGreater(engine.stats["delays"], 0)
        self.assertEqual(engine.query(atom), self.wfs(text, atom))

    def test_answer_completion_drops_a_self_supporting_answer(self):
        # s1(a) is conditional while not s2(a, a) is delayed, and the
        # second rule derives s1(d) from it; then s1(d) props itself
        # up.  Once s1(a) is true, s1(d)'s only support is s1(d): an
        # unfounded set, so false — not undefined.  (Found by fuzzing.)
        text = ("p(a, a). "
                "s1(Y) :- p(Y, a), not s2(Y, Y). "
                "s1(d) :- s1(X), not s1(X). "
                "s2(X, X) :- s1(Y), t1(X, Y), X != X, not s2(X, Y).")
        engine = SLGEngine(parse(text))
        atom = query_atom("s1(X)")
        self.assertEqual(engine.query(atom), ({("a",)}, set()))
        self.assertEqual(engine.query(atom), self.wfs(text, atom))
        self.assertGreater(engine.stats["unfounded answers"], 0)

    def test_a_bottom_component_completes_before_anything_is_delayed(self):
        # s(b, b) waits on not s(b, b), itself, and on not s(b, d), a
        # table with no answers.  Both waits sit in one closed segment
        # of the completion stack.  Completing s(b, d)'s component on
        # its own decides the second wait, which proves s(b, b) and
        # fails the first; delaying the whole segment would delay both.
        # (Found by fuzzing a version without Tarjan's algorithm.)
        engine = SLGEngine(parse(
            "e(d, b). e(b, b). s(b, X) :- e(Z, X), not s(X, Z)."))
        self.assertEqual(engine.query(query_atom("s(b, X)")),
                         ({("b", "b")}, set()))
        self.assertEqual(engine.stats["delays"], 0)

    def test_conditions_stay_minimal_after_simplification(self):
        # p(a) is first undefined under {not q(a), not u(a)} and
        # {not u(a), not w(a)}.  q(a) turns out false, which shrinks
        # the first to {not u(a)}, and that makes the second redundant.
        text = ("e(a). f(b). "
                "u(X) :- e(X), not u(X). "
                "w(X) :- e(X), not w(X). "
                "p(X) :- e(X), not q(X), not u(X). "
                "p(X) :- e(X), not u(X), not w(X). "
                "q(X) :- p(X), f(X).")
        engine = SLGEngine(parse(text))
        self.assertEqual(engine.query(query_atom("p(a)")), (set(), {("a",)}))
        self.assertEqual(engine.tables[engine.root][("a",)],
                         {frozenset({("-", ("u", ("a",)))})})

    def test_the_table_space_is_kept_between_queries(self):
        engine = SLGEngine(parse(load("reachability.dl")))
        engine.query(query_atom("path(n5, X)"))
        kept = dict(engine.tables)
        engine.query(query_atom("path(n3, X)"))     # reads path(n5, X)
        self.assertEqual(len(engine.tables), 16)
        self.assertTrue(all(engine.tables[k] is v for k, v in kept.items()))
        work = dict(engine.stats)
        self.assertEqual(len(engine.query(query_atom("path(n5, X)"))[0]), 3)
        self.assertEqual(engine.stats, work)          # nothing re-solved
        # an error part way through leaves no half-built table behind
        engine = SLGEngine(parse("n(a). n(1). t(sum(X)) :- n(X)."
                                 "m(X) :- n(X)."))
        engine.query(query_atom("m(X)"))
        with self.assertRaises(DatalogError):
            engine.query(query_atom("t(X)"))
        self.assertEqual(engine.tables, {})
        self.assertEqual(len(engine.query(query_atom("m(X)"))[0]), 2)

    def test_refuses_retraction(self):
        with self.assertRaisesRegex(DatalogError, "incremental.py"):
            SLGEngine(parse("p(a). p(a)~."))

    def test_constraints_true_false_and_undefined(self):
        # win(a) is undefined (a loop through negation), win(b) true
        engine = SLGEngine(parse(
            "move(a, a). move(b, c). win(X) :- move(X, Y), not win(Y)."
            ":- win(X). :- move(X, Y), not win(X). :- move(X, X), X != a."))
        [(c, found)] = engine.counterexamples()
        self.assertEqual((str(c), found), (":- win(X).", [{"X": "b"}]))
        self.assertEqual(
            [(str(c), f) for c, f in engine.counterexamples(undefined=True)],
            [(":- win(X).", [{"X": "a"}]),
             (":- move(X, Y), not win(X).", [{"X": "a", "Y": "a"}])])
        code, out, _ = _run_datalog_cli(
            self, "move(a, a). win(X) :- move(X, Y), not win(Y)."
            ":- win(X).", "-q", "move(X, Y)", tool="slg")
        self.assertEqual(code, 0)        # undefined is not violated
        self.assertIn("% 1 integrity constraint checked: none violated\n"
                      "constraint undefined: :- win(X).   "
                      "(1 undefined counterexample)\n", out)

    def test_local_scheduling_completes_each_group_when_its_work_ends(self):
        # every component of eight queens is a single table, and each is
        # completed alone, as soon as its own work runs out: one
        # completion per table that is not just facts (a single global
        # work queue completed them in 54 large groups)
        e = SLGEngine(parse(load("queens.dl")))
        true, _undefined = e.query(query_atom(
            "queens8(X0, X1, X2, X3, X4, X5, X6, X7)"))
        self.assertEqual(len(true), 92)
        derived = [k for k in e.tables
                   if any(body for _h, body in e.by_pred[k[0], len(k[1])])]
        self.assertEqual(e.stats["completions"], len(derived))

    def test_subsumptive_tabling_serves_calls_from_a_general_table(self):
        clauses = parse(load("from-start.dl"))
        variant, subsumptive = SLGEngine(clauses), SLGEngine(clauses, True)
        atom = query_atom("from_start(Y)")
        self.assertEqual(variant.query(atom), subsumptive.query(atom))
        # path(X, Y) serves even the calls its own rule makes while
        # it grows: three tables, path, edge and from_start
        self.assertEqual((len(variant.tables), len(subsumptive.tables)),
                         (7202, 3))
        self.assertEqual(subsumptive.sliced, {})     # none left waiting
        self.assertEqual(variant.stats["subsumed calls"], 0)
        self.assertGreater(subsumptive.stats["subsumed calls"], 0)
        # a negation is never subsumed: it keeps its own ground table
        e = SLGEngine(parse("p(a). p(b). q(X) :- p(X), not r(X). r(b)."), True)
        self.assertEqual(e.query(query_atom("q(X)")), ({("a",)}, set()))

    def test_a_rebuild_keeps_a_table_under_its_own_pattern(self):
        # p(a, _) reads p(_, _), so p(_, _) is rebuilt first; rebuilding
        # p(a, _) must not then be served by it, or the table vanishes
        # and counts as changed, rebuilding everything that reads it
        e = SLGEngine(parse("e(a, b). e(b, c). q(a). "
                            "p(X, Y) :- e(X, Y). p(X, Y) :- q(X), p(W, Y). "
                            "top(Y) :- p(a, Y)."), True)
        e.query(query_atom("top(Y)"))
        e.apply("e(c, d).")
        self.assertIn(("p", ("a", None)), e.tables)
        self.assertEqual(e.apply("q(z)."), (3, 1))   # stops at p(a, _)
        self.assertEqual(e.query(query_atom("top(Y)")),
                         ({("b",), ("c",), ("d",)}, set()))

    def test_subsuming_picks_the_most_specific_general_table(self):
        from tiny_datalog.tabling import subsuming
        F, T = False, True              # free_positions: True is free
        finished = {"p": {(T, T): {(None, None)}, (F, T): {("a", None)},
                          (T, F): {(None, "c")}}}
        self.assertEqual(subsuming(finished, ("p", ("a", "b"))),
                         ("p", ("a", None)))
        self.assertEqual(subsuming(finished, ("p", ("b", "c"))),
                         ("p", (None, "c")))
        self.assertEqual(subsuming(finished, ("p", ("b", None))),
                         ("p", (None, None)))
        # a variant is not a generalisation, and nothing is free of q
        self.assertIsNone(subsuming(finished, ("p", (None, None))))
        self.assertIsNone(subsuming(finished, ("q", ("a",))))

    def test_a_partly_bound_served_call_reads_an_index(self):
        # every path(X, Y) with X bound is served by path(_, _), and
        # reads only its own slice of it
        text = (" ".join("edge(n%d, n%d)." % (i, i + 1) for i in range(1, 9))
                + "path(X, Y) :- edge(X, Y)."
                  "path(X, Z) :- path(X, Y), edge(Y, Z)."
                  "pairs(X, Y) :- path(X, Y)."
                  "from(X, Y) :- pairs(X, Z), path(X, Y).")
        variant, served = SLGEngine(parse(text)), SLGEngine(parse(text), True)
        atom = query_atom("from(X, Y)")
        self.assertEqual(served.query(atom), variant.query(atom))
        self.assertIn((("path", (None, None)), (0,)), served.indexes)
        # an update throws the index away; the rebuild makes it anew
        served.apply("edge(n9, n10).")
        self.assertIn(("n1", "n10"), served.indexes[
            (("path", (None, None)), (0,))][("n1",)])
        self.assertEqual(len(served.query(atom)[0]), 45)

    def test_aggregates_fold_once_their_body_table_is_complete(self):
        text = ("e(a, 1). e(a, 2). e(b, 5). t(X, sum(V)) :- e(X, V)."
                "n(count(X)) :- t(X, _). big(X) :- t(X, S), S > 2.")
        e = SLGEngine(parse(text))
        self.assertEqual(e.query(query_atom("t(X, S)")),
                         ({("a", 3), ("b", 5)}, set()))
        self.assertEqual(e.query(query_atom("t(a, 3)")), ({("a", 3)}, set()))
        self.assertEqual(e.query(query_atom("t(a, 4)")), (set(), set()))
        self.assertEqual(e.query(query_atom("n(C)")), ({(2,)}, set()))
        self.assertEqual(e.query(query_atom("big(X)")),
                         ({("a",), ("b",)}, set()))

    def test_refuses_recursive_and_undefined_aggregates(self):
        for text, needle in (
                ("q(1). q(count(N)) :- q(N).", "aggregation through recursion"),
                ("move(a, b). move(b, a). win(X) :- move(X, Y), not win(Y)."
                 "n(count(X)) :- win(X).", "undefined answers")):
            with self.subTest(program=text):
                with self.assertRaisesRegex(DatalogError, needle):
                    SLGEngine(parse(text)).query(query_atom(
                        "q(N)" if text.startswith("q") else "n(C)"))

    def test_cli_counts_subsumed_calls(self):
        r = subprocess.run(
            [sys.executable, os.path.join(HERE, "slg.py"),
             os.path.join(HERE, "programs", "from-start.dl"),
             "-q", "from_start(Y)", "-s"],
            capture_output=True, text=True, check=True)
        self.assertIn("3 subgoal tables", r.stdout)
        self.assertIn("subsumed calls)", r.stdout)

    def test_cli_names_undefined_answers_and_their_conditions(self):
        r = subprocess.run(
            [sys.executable, os.path.join(HERE, "slg.py"),
             os.path.join(HERE, "programs", "win.dl"), "-q", "win(X)"],
            capture_output=True, text=True, check=True)
        self.assertIn("win(a).   undefined: if not win(b)", r.stdout)
        self.assertIn("(0 true, 2 undefined;", r.stdout)


class AnswerSubsumptionTests(unittest.TestCase):
    """Recursion through min or max in the tabled engines (lattice.py):
    each table keeps one best answer per group."""

    def engines(self, text):
        clauses = parse(text)
        return [TabledEngine(clauses), SLGEngine(clauses),
                SLGEngine(clauses, True)]

    def answers(self, engine, goal):
        found = engine.query(query_atom(goal))
        if isinstance(engine, SLGEngine):
            self.assertEqual(found[1], set())
            found = found[0]
        return found

    def test_earliest_arrival(self):
        with open(os.path.join(HERE, "programs", "earliest.dl")) as fh:
            text = fh.read()
        with self.assertRaises(StratificationError):   # lesson 13's verdict
            run_program(text)
        for e in self.engines(text):
            with self.subTest(engine=e):
                self.assertEqual(self.answers(e, "arrive(X, T)"), {
                    ("london", 7), ("brussels", 10), ("paris", 11),
                    ("lyon", 14), ("rome", 18)})
                # a bound value reads the whole group, then filters
                self.assertEqual(self.answers(e, "arrive(rome, 19)"), set())
                self.assertEqual(self.answers(e, "arrive(rome, 18)"),
                                 {("rome", 18)})
                # losing a leg makes an arrival later: rebuilt from empty
                e.apply("leg(lyon, rome, 14, 18)~.")
                self.assertEqual(self.answers(e, "arrive(rome, T)"),
                                 {("rome", 19)})

    def test_max_keeps_the_largest(self):
        for e in self.engines("e(a, b). e(b, c). e(c, a). v(a, 1). v(b, 3). "
                              "m(X, max(N)) :- v(X, N). "
                              "m(Y, max(N)) :- m(X, N), e(X, Y)."):
            with self.subTest(engine=e):
                self.assertEqual(self.answers(e, "m(X, N)"),
                                 {("a", 3), ("b", 3), ("c", 3)})

    def test_a_reader_waits_for_the_best_answer(self):
        # t reads m from outside; a value m later improves on must not
        # stay in t's table
        text = ("e(a, b). e(b, c). e(c, d). e(a, d). s(a, 9). w(c, 1). "
                "m(X, min(V)) :- s(X, V). "
                "m(Y, min(V)) :- m(X, V), e(X, Y). "
                "m(Y, min(W)) :- m(Y, _), w(Y, W). "
                "t(X, V) :- m(X, V).")
        for e in self.engines(text):
            with self.subTest(engine=e):
                self.assertEqual(self.answers(e, "t(X, V)"), {
                    ("a", 9), ("b", 9), ("c", 1), ("d", 1)})

    def test_widest_path_needs_a_pair_of_rules(self):
        # min(B, W) without arithmetic: one rule per case.  The one
        # for B < W fails the monotonicity check alone; as a pair, both
        # pass
        with open(os.path.join(HERE, "programs", "widest.dl")) as fh:
            text = fh.read()
        for e in self.engines(text):
            with self.subTest(engine=e):
                self.assertEqual(self.answers(e, "wide(X, B)"), {
                    ("bristol", 40), ("cardiff", 30), ("dover", 30),
                    ("exeter", 20)})
        alone = "\n".join(line for line in text.splitlines()
                          if "W <= B" not in line)
        with self.assertRaisesRegex(DatalogError, "monotone"):
            TabledEngine(parse(alone))

    def test_two_predicates_recurse_through_min_together(self):
        text = ("leg(london, paris, 9, 11). leg(paris, rome, 12, 15). "
                "leg(paris, rome, 10, 13). leg(london, rome, 8, 20). "
                "hub(paris). hub(london). start(london, 7). "
                "arrive(C, min(T)) :- start(C, T). "
                "arrive(To, min(Arr)) :- ready(From, T), "
                "leg(From, To, Dep, Arr), T <= Dep. "
                "ready(C, min(T)) :- arrive(C, T), hub(C). "
                "late(C) :- arrive(C, T), T > 12.")
        for e in self.engines(text):
            with self.subTest(engine=e):
                self.assertEqual(self.answers(e, "arrive(X, T)"), {
                    ("london", 7), ("paris", 11), ("rome", 15)})
                # read from outside, both wait for the pair to complete
                self.assertEqual(self.answers(e, "late(X)"), {("rome",)})

    def test_refusals(self):
        for text, message in [
            ("e(a, b). m(a, 1). m(Y, min(V)) :- n(Y, V). "
             "n(Y, max(V)) :- m(X, V), e(X, Y).", "n takes max"),
            # a pair whose value is neither operand of the test
            ("e(a, b, 1). m(a, 1). "
             "m(Y, max(U)) :- m(X, B), e(X, Y, W), e(Y, X, U), B < W. "
             "m(Y, max(W)) :- m(X, B), e(X, Y, W), e(Y, X, U), W <= B.",
             "monotone"),
            # a smaller V could fail W <= V: not monotone
            ("w(a, 1). m(a, 2). m(Y, min(W)) :- m(Y, V), w(Y, W), W <= V.",
             "monotone"),
            ("e(a, b). m(a, 1). m(Y, min(V)) :- m(X, V), e(X, Y), "
             "e(V, Y).", "monotone"),
            ("e(a, b). m(a, 1). m(V, min(V)) :- m(X, V), e(X, V).",
             "monotone"),
            # the value tested against its own group: a better m(2, _)
            # costs m(3, _) its answer, so a later query lost it
            ("m(2, 2). m(3, min(X)) :- m(X, X). m(2, min(X)) :- s(X). "
             "s(1).", "monotone"),
            ("e(a, b). m(a, 1). m(Y, min(V)) :- n(Y, V). "
             "n(Y, V) :- m(X, V), e(X, Y).", "n does not take min"),
            ("e(a, b). m(a, 1). m(Y, min(V)) :- m(X, V), e(X, Y). "
             "m(Y, V) :- m(Y, V), e(Y, Y).", "every rule"),
            ("e(a, b). m(a, 1). m(Y, min(V)) :- m(X, V), e(X, Y). "
             "t(X) :- e(X, _), not m(X, 1).", "best answers"),
        ]:
            for make in (TabledEngine, SLGEngine):
                with self.subTest(program=text, engine=make):
                    with self.assertRaisesRegex(DatalogError, message):
                        make(parse(text))
        # a min that does not itself recurse is an ordinary fold, even
        # on a predicate that recurses through its other rules
        text = ("e(a, 1). e(a, 2). f(b, a). p(X, min(V)) :- e(X, V). "
                "p(Y, V) :- f(Y, X), p(X, V).")
        for e in self.engines(text):
            with self.subTest(engine=e):
                self.assertEqual(self.answers(e, "p(X, V)"),
                                 {("a", 1), ("b", 1)})
        # count and sum are no lattice: still refused, as lesson 13 says
        with self.assertRaises(StratificationError):
            TabledEngine(parse("q(1). q(count(N)) :- q(N)."))
        # slg.py keeps lattices to stratified programs: no delays
        with self.assertRaisesRegex(StratificationError, "min or max"):
            SLGEngine(parse("e(a, b). m(a, 1). "
                            "m(Y, min(V)) :- m(X, V), e(X, Y). "
                            "w(X) :- e(X, Y), not w(Y)."))
