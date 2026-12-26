"""Maintenance under updates (incremental.py)."""

import random
import unittest

from tiny_datalog import subsumption
from tiny_datalog.datalog import (
    DatalogError, Engine, format_fact, parse, Program, proof, run_program,
    SafetyError)
from tiny_datalog.incremental import IncrementalEngine
from tests.helpers import load


class IncrementalTests(unittest.TestCase):
    GRAPH = load("dred-graph.dl")

    def test_support_round_a_cycle_is_no_support(self):
        # cut the only way into a cycle: a and b still derive each
        # other, and both strategies must see that as no derivation
        text = ("e(s, a). e(a, b). e(b, a). e(b, c)."
                "reach(X) :- e(s, X). reach(Y) :- reach(X), e(X, Y).")
        for strategy in ("dred", "bf"):
            with self.subTest(strategy=strategy):
                inc = IncrementalEngine(text)
                inc.delete("e(s, a).", strategy=strategy)
                self.assertEqual(inc.rels.get("reach", set()), set())

    def recompute(self, inc):
        """Fresh from-scratch evaluation of inc's current base facts."""
        clauses = [c for c in parse(self.GRAPH) if c.body]
        engine = Engine(Program(clauses))
        for pred, tup in inc.base:
            engine.rels[pred].add(tup)
        engine.run()
        return engine.rels

    def test_insert_matches_recompute(self):
        inc = IncrementalEngine(self.GRAPH)
        stats = inc.insert("edge(n5, n6).")
        self.assertEqual(stats["inserted"], 1)
        self.assertEqual(dict(inc.rels), dict(self.recompute(inc)))

    def test_incremental_maintains_compiled_classification(self):
        # lesson 10: the classifier's output is a materialisation; one
        # axiom in, five facts derived; retiring it restores exactly
        emitted_rules = subsumption.load(
            load("family-ontology.dl")).datalog()
        from tiny_datalog.datalog import format_fact as _ff
        text = "\n".join(str(r) for r in emitted_rules)
        inc = IncrementalEngine(text)
        before = set(inc.rels["subs"])
        st = inc.insert("isa1(parent, taxpayer). concept(taxpayer).")
        self.assertEqual(st, {"inserted": 2, "derived": 5})
        self.assertIn(("grandfather", "taxpayer"), inc.rels["subs"])
        inc.delete("isa1(parent, taxpayer).", strategy="bf")
        inc.delete("concept(taxpayer).")
        self.assertEqual(set(inc.rels["subs"]), before)

    def test_bf_delete_matches_dred_and_recompute(self):
        # same affected set, same survivors, opposite work profile
        dred = IncrementalEngine(self.GRAPH)
        d = dred.delete("edge(n3, n4).")
        bf = IncrementalEngine(self.GRAPH)
        b = bf.delete("edge(n3, n4).", strategy="bf")
        self.assertEqual(dict(bf.rels), dict(dred.rels))
        self.assertEqual(dict(bf.rels), dict(self.recompute(bf)))
        self.assertEqual(b["affected"], d["over_deleted"])
        self.assertEqual(b["confirmed"], d["rederived"])
        self.assertEqual(b["removed"], d["net_removed"])
        # deterministic search order, so the work counter is stable
        self.assertEqual(b["backward_checks"], 8)

    def test_bf_support_must_be_well_founded(self):
        # a cycle must not keep itself alive: after edge(c, a) goes, the
        # paths around the a-b-c loop have no acyclic support left, even
        # though each still "derives" from another doomed path fact
        cyc = ("edge(a, b). edge(b, c). edge(c, a). edge(a, d).\n"
               "path(X, Y) :- edge(X, Y).\n"
               "path(X, Z) :- edge(X, Y), path(Y, Z).\n")
        bf = IncrementalEngine(cyc)
        stats = bf.delete("edge(c, a).", strategy="bf")
        self.assertEqual(stats["removed"], 9)
        fresh = run_program(cyc.replace("edge(c, a). ", ""))
        self.assertEqual({p: s for p, s in bf.rels.items() if s},
                         {p: s for p, s in fresh.rels.items() if s})

    def test_bf_disturbs_only_what_died(self):
        # lesson 10's headline: deleting the README's remediation edge
        # affects 112 facts and kills exactly one — the edge itself.
        # Every derived fact survives (pkg4 reaches pkg13 via pkg8), so
        # uses(pkg4, pkg13) is still true and pkg4 is still exposed:
        # the fix from the --explain tree changed nothing at all.
        inc = IncrementalEngine(load("supply-chain.dl"))
        stats = inc.delete("depends(pkg4, pkg13).", strategy="bf")
        self.assertEqual(stats["affected"], 112)
        self.assertEqual(stats["confirmed"], 111)
        self.assertEqual(stats["removed"], 1)
        self.assertNotIn(("pkg4", "pkg13"), inc.rels["depends"])
        self.assertIn(("pkg4", "pkg13"), inc.rels["uses"])
        self.assertIn(("pkg4", "cve_2026_0001"), inc.rels["exposed"])

    def test_delete_with_alternative_route_rederives(self):
        inc = IncrementalEngine(self.GRAPH)
        stats = inc.delete("edge(n3, n4).")
        # paths reachable via the n2 -> n4 shortcut survive DRed
        self.assertIn(("n2", "n4"), inc.rels["path"])
        self.assertIn(("n1", "n5"), inc.rels["path"])
        self.assertNotIn(("n3", "n4"), inc.rels["path"])
        self.assertGreater(stats["rederived"], 0)
        self.assertEqual(dict(inc.rels), dict(self.recompute(inc)))

    def test_delete_cutting_reachability(self):
        inc = IncrementalEngine(self.GRAPH)
        inc.delete("edge(n4, n5).")
        self.assertEqual({t for t in inc.rels["path"] if t[1] == "n5"},
                         set())
        self.assertEqual(dict(inc.rels), dict(self.recompute(inc)))

    def test_delete_then_reinsert_roundtrips(self):
        inc = IncrementalEngine(self.GRAPH)
        before = {p: set(ts) for p, ts in inc.rels.items()}
        inc.delete("edge(n2, n4).")
        inc.insert("edge(n2, n4).")
        self.assertEqual({p: set(ts) for p, ts in inc.rels.items()}, before)

    def test_only_base_facts_deletable(self):
        inc = IncrementalEngine(self.GRAPH)
        with self.assertRaises(DatalogError):
            inc.delete("path(n1, n3).")

    def test_negation_rejected(self):
        with self.assertRaises(DatalogError):
            IncrementalEngine("p(a). q(X) :- p(X), not r(X).")

    def test_a_repaired_state_still_explains_itself(self):
        # every fact an update derives is stamped after what it rests
        # on, so explain() finds it a derivation, never "(base fact)"
        rng = random.Random(20261226)
        rules = ("path(X, Y) :- edge(X, Y). "
                 "path(X, Z) :- path(X, Y), path(Y, Z). "
                 "loop(X) :- path(X, X). edge(X, X) :- hub(X).")
        nodes = "abcde"
        for strategy in ("dred", "bf"):
            for i in range(25):
                inc = IncrementalEngine(rules + " hub(a). edge(a, b).")
                for _ in range(6):
                    gone = [f for f in sorted(inc.base) if rng.random() < .3]
                    new = ["edge(%s, %s)." % (rng.choice(nodes),
                                              rng.choice(nodes))
                           for _ in range(rng.randint(0, 3))]
                    inc.apply(" ".join([format_fact(*f)[:-1] + "~."
                                        for f in gone] + new), strategy)
                    stamps = inc.engine.first_seen
                    facts = {(p, t) for p, ts in inc.rels.items() for t in ts}
                    with self.subTest(strategy=strategy, iteration=i):
                        self.assertEqual(set(stamps), facts)
                        for f in facts:
                            step = proof(inc.engine, *f)[0]
                            self.assertEqual(step.rule is None, f in inc.base)
                            for p in step.premises:
                                self.assertLess(stamps[p.pred, p.args],
                                                stamps[f])


class IncrementalValidationTests(unittest.TestCase):
    GRAPH = load("dred-graph.dl")

    def test_invalid_facts_rejected(self):
        inc = IncrementalEngine(self.GRAPH)
        for bad in ("edge(a, b, c).",      # arity mismatch
                    "edge(X, n2).",        # not ground
                    "edge(s(a), n2).",     # function symbol
                    "edge(a, b) @ 3."):    # weight
            with self.assertRaises(DatalogError):
                inc.insert(bad)

    def test_emptied_predicate_matches_fresh_recompute(self):
        inc = IncrementalEngine("""
            edge(a, b).
            path(X, Y) :- edge(X, Y).
            path(X, Z) :- edge(X, Y), path(Y, Z).
        """)
        inc.delete("edge(a, b).")
        fresh = Engine(Program([c for c in parse(self.GRAPH) if c.body]))
        fresh.run()
        self.assertEqual(dict(inc.rels), dict(fresh.rels))

    def test_a_failed_update_changes_nothing(self):
        # the comparison fails only once the repair is under way: after
        # the deletion, and after the new fact has gone in
        text = ("n(1). n(2). small(X) :- n(X), X < 3. "
                "both(X, Y) :- small(X), small(Y).")
        for strategy in ("dred", "bf"):
            for update in (lambda i: i.apply("n(1)~. n(oops).", strategy),
                           lambda i: i.apply("n(1)~. new(a, b). n(oops).",
                                             strategy),
                           lambda i: i.insert("n(0). n(oops)."),
                           lambda i: i.delete("n(1). n(7).", strategy)):
                inc = IncrementalEngine(text)
                rels = inc.rels
                state = lambda: ({p: set(t) for p, t in inc.rels.items()},
                                 set(inc.base), dict(inc.program.arity),
                                 dict(inc.engine.first_seen))
                before = state()
                with self.subTest(strategy=strategy):
                    with self.assertRaises(DatalogError):
                        update(inc)
                    self.assertEqual(state(), before)
                    self.assertIs(inc.rels, rels)
                    # and it is still a working engine
                    inc.apply("n(1)~. n(0).", strategy)
                    self.assertEqual(inc.rels["small"], {(0,), (2,)})

    def test_deleting_a_fact_twice_is_one_deletion(self):
        for strategy in ("dred", "bf"):
            inc = IncrementalEngine("e(a, b). p(X) :- e(X, _).")
            self.assertEqual(
                inc.delete("e(a, b). e(a, b).", strategy)["deleted"], 1)
            self.assertEqual(dict(inc.rels), {})


class RetractionTests(unittest.TestCase):
    def test_core_engine_rejects_retraction(self):
        with self.assertRaises(SafetyError) as cm:
            run_program("edge(a, b)~.")
        self.assertIn("incremental.py", str(cm.exception))

    def test_apply_mixed_update_script(self):
        inc = IncrementalEngine(load("dred-graph.dl"))
        stats = inc.apply("edge(n3, n4)~.  edge(n2, n9).")
        self.assertEqual(stats["deleted"], 1)
        self.assertEqual(stats["inserted"], 1)
        self.assertIn(("n1", "n9"), inc.rels["path"])
        self.assertNotIn(("n3", "n4"), inc.rels["path"])

    def test_insert_refuses_retractions(self):
        inc = IncrementalEngine(load("dred-graph.dl"))
        with self.assertRaises(DatalogError):
            inc.insert("edge(a, b)~.")

    def test_retraction_round_trips_through_str(self):
        clause = parse("edge(a, b)~.")[0]
        self.assertTrue(clause.retract)
        self.assertEqual(str(clause), "edge(a, b)~.")
