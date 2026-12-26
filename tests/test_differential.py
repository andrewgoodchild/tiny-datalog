"""Every engine against every other, on fixed and on random programs."""

import os
import random
import unittest

from tiny_datalog.core import _tarjan, holds, is_comparison
from tiny_datalog.datalog import (
    Atom, Engine, format_fact, match_answers, parse, Program, run_program,
    Var, violations)
from tiny_datalog.engines import ENGINES
from tiny_datalog.incremental import IncrementalEngine
from tiny_datalog.semantics import well_founded
from tiny_datalog.slg import SLGEngine
from tiny_datalog.tabling import TabledEngine
from tests.helpers import load, query_atom


class ConformanceTests(unittest.TestCase):
    """One semantics, many algorithms: every applicable strategy must
    return identical answers.  (AbcDatalog's shared-suite pattern.)"""

    CASES = [
        ("ancestor", load("family.dl"), "ancestor(abe, X)"),
        ("reachability", load("reachability.dl"), "path(n5, X)"),
        ("same-generation", load("same-generation.dl"), "sg(cal, Y)"),
        ("even-odd", load("even-odd.dl"), "even(n1, X)"),
        ("tweety", load("tweety.dl"), "flies(X)"),   # stratified negation
    ]

    def test_all_strategies_agree(self):
        for name, text, q in self.CASES:
            atom = query_atom(q)
            clauses = parse(text)
            reference = set(match_answers(
                atom, run_program(text).rels.get(atom.pred, ())))
            for engine, strategy in ENGINES.items():
                with self.subTest(case=name, engine=engine):
                    self.assertTrue(strategy.handles(clauses))
                    self.assertEqual(strategy(clauses).answers(atom),
                                     reference)


class DifferentialFuzzTests(unittest.TestCase):
    """Randomised differential testing: generate stratified programs by
    construction, then demand that every applicable strategy agrees.

    The conformance suite pins five hand-written cases; this pins the
    *property* they were sampling.  Seeded, so a failure is replayable;
    the iteration count is CI-sized by default and raisable for a real
    soak:

        TINY_DATALOG_FUZZ=3000 python3 tests.py DifferentialFuzzTests
    """

    DOMAIN = ["a", "b", "c", "d"]
    VARS = ["X", "Y", "Z"]
    COMPARE = ["<", "<=", ">", ">=", "=", "!="]
    EDB = [("p", 2), ("q", 2), ("r", 1)]

    @staticmethod
    def iterations(default):
        return int(os.environ.get("TINY_DATALOG_FUZZ", default))

    def _facts(self, rng):
        out = []
        for name, arity in self.EDB:
            for _ in range(rng.randint(0, 5)):
                args = [rng.choice(self.DOMAIN) for _ in range(arity)]
                out.append("%s(%s)." % (name, ", ".join(args)))
        return out

    def _rule(self, rng, head, arity, positive_pool, negative_pool):
        """A safe rule: head, compared and negated variables are always
        bound by a positive literal, which is what validate() demands."""
        body, bound = [], []
        for _ in range(rng.randint(1, 2)):
            name, ar = rng.choice(positive_pool)
            args = []
            for _ in range(ar):
                if rng.random() < 0.15:
                    args.append(rng.choice(self.DOMAIN))
                else:
                    v = rng.choice(self.VARS)
                    args.append(v)
                    bound.append(v)
            body.append("%s(%s)" % (name, ", ".join(args)))
        bound = sorted(set(bound))
        if bound and rng.random() < 0.35:
            # a comparison, at any position: written before the literal
            # that binds it, it tests every engine's evaluation order
            right = (rng.choice(bound) if rng.random() < 0.6
                     else rng.choice(self.DOMAIN))
            body.insert(rng.randint(0, len(body)), "%s %s %s" % (
                rng.choice(bound), rng.choice(self.COMPARE), right))
        if negative_pool and bound and rng.random() < 0.4:
            name, ar = rng.choice(negative_pool)
            args = [rng.choice(bound) for _ in range(ar)]
            body.append("not %s(%s)" % (name, ", ".join(args)))
        head_args = [rng.choice(bound) if bound and rng.random() < 0.8
                     else rng.choice(self.DOMAIN) for _ in range(arity)]
        return "%s(%s) :- %s." % (head, ", ".join(head_args),
                                  ", ".join(body))

    def _program(self, rng, negation=True, aggregates=True):
        """Stratified by construction: negation only ever points at a
        strictly lower stratum, recursion only within one."""
        s1 = [("s1", rng.choice([1, 2]))]
        s2 = [("t1", rng.choice([1, 2]))]
        rules = []
        for name, arity in s1:
            for _ in range(rng.randint(1, 2)):
                rules.append(self._rule(rng, name, arity, self.EDB + s1,
                                        self.EDB if negation else []))
        for name, arity in s2:
            for _ in range(rng.randint(1, 2)):
                rules.append(self._rule(
                    rng, name, arity, self.EDB + s1 + s2,
                    (self.EDB + s1) if negation else []))
        top = []
        if aggregates and rng.random() < 0.4:
            # an aggregate a stratum up: group by one variable of a body
            # literal, fold another (count, min and max: the domain is
            # strings, which sum refuses)
            name, ar = rng.choice(self.EDB + s1 + s2)
            args = [rng.choice(self.VARS) for _ in range(ar)]
            func = rng.choice(["count", "min", "max"])
            if ar == 2 and args[0] != args[1] and rng.random() < 0.7:
                top = [("a1", 2)]
                rules.append("a1(%s, %s(%s)) :- %s(%s)." % (
                    args[0], func, args[1], name, ", ".join(args)))
            else:
                top = [("a1", 1)]
                rules.append("a1(%s(%s)) :- %s(%s)." % (
                    func, args[-1], name, ", ".join(args)))
        if rng.random() < 0.5:
            # an integrity constraint: a rule body with no head, which
            # every engine checks and none may let change an answer
            rule = self._rule(rng, "c", 1, self.EDB + s1 + s2,
                              (self.EDB + s1 + s2) if negation else [])
            rules.append(":-" + rule.split(":-", 1)[1])
        return "\n".join(self._facts(rng) + rules), s1 + s2 + top

    def _update(self, rng, clauses):
        """A random update script for apply() -- retract some facts the
        program has, insert some it may not -- and the program as it is
        after it, as text."""
        facts = [c for c in clauses if not c.body and not c.constraint]
        gone = rng.sample(facts, min(len(facts), rng.randint(0, 3)))
        new = parse(" ".join(self._facts(rng)[:rng.randint(0, 3)]))
        script = " ".join(["%s~." % str(c.head) for c in gone]
                          + [str(c) for c in new])
        after = [c for c in clauses if c not in gone] + new
        return script, "\n".join(map(str, after))

    def _query(self, rng, idb):
        name, arity = rng.choice(idb)
        args = [rng.choice(self.DOMAIN) if rng.random() < 0.5 else "X%d" % i
                for i in range(arity)]
        return query_atom("%s(%s)" % (name, ", ".join(args)))

    def test_all_strategies_agree_on_random_programs(self):
        # each program is asked one random query (constants exercise
        # magic's and tabling's bound arguments) plus an all-variable
        # query per derived predicate, so every derived relation must
        # come out whole and identical from every engine
        rng = random.Random(20260823)
        for i in range(self.iterations(400)):
            negation = rng.random() < 0.6
            text, idb = self._program(rng, negation)
            clauses = parse(text)
            atoms = [self._query(rng, idb)] + [
                Atom(name, tuple(Var("X%d" % j) for j in range(arity)))
                for name, arity in idb]
            reference = run_program(text)
            for engine, strategy in ENGINES.items():
                if not strategy.handles(clauses):
                    continue
                with self.subTest(iteration=i, program=text, engine=engine):
                    # one engine for every query: the tabled engines
                    # answer the later ones from their table space
                    run = strategy(clauses)
                    for atom in atoms:
                        self.assertEqual(
                            run.answers(atom),
                            set(match_answers(
                                atom, reference.rels.get(atom.pred, ()))),
                            "query %s" % atom)
                    self.assertEqual(violations(run.counterexamples()),
                                     reference.violations())

    def test_tabled_engines_repair_their_tables_after_updates(self):
        # incremental tabling: query, change the facts, query again, and
        # the kept tables plus the rebuilt ones must give what a fresh
        # evaluation of the changed program gives.  Lazy engines only
        # mark tables stale, and each round asks only some queries, so
        # stale tables pile up across updates before one is read
        rng = random.Random(20261031)
        for i in range(self.iterations(300)):
            text, idb = self._program(rng, rng.random() < 0.6)
            clauses = parse(text)
            atoms = [self._query(rng, idb)] + [
                Atom(name, tuple(Var("X%d" % j) for j in range(arity)))
                for name, arity in idb]
            engines = [(make(clauses), lazy) for lazy in (False, True)
                       for make in (TabledEngine, SLGEngine,
                                    lambda c: SLGEngine(c, True))]
            for engine, _lazy in engines:
                for atom in atoms:
                    engine.query(atom)
            for last in (False, False, True):
                script, text = self._update(rng, clauses)
                clauses = parse(text)
                reference = run_program(text)
                asked = [a for a in atoms if last or rng.random() < 0.5]
                for engine, lazy in engines:
                    with self.subTest(iteration=i, program=text,
                                      update=script, engine=engine,
                                      lazy=lazy):
                        engine.apply(script, lazy)
                        for atom in asked:
                            found = engine.query(atom)
                            if isinstance(engine, SLGEngine):
                                self.assertEqual(found[1], set())
                                found = found[0]
                            self.assertEqual(found, set(match_answers(
                                atom, reference.rels.get(atom.pred, ()))),
                                "query %s" % atom)
                        self.assert_explanations_hold(engine)

    def _lattice_program(self, rng):
        """A program whose m, and sometimes n, recurse through min or
        max, monotone by construction, and the stratified program it
        must agree with: each lattice rule derives every value into
        mall (nall), folded once at the end.  Some recursive rules come
        as a pair, `V < W` in one and its negation in the other, each
        taking V or W: between them, a min or max of the two.  Returns
        (rules, reference rules, derived predicates)."""
        func = rng.choice(["min", "max"])
        arity = rng.choice([1, 2, 3])
        idx = rng.randrange(arity)
        names = ["m", "n"] if rng.random() < 0.4 else ["m"]
        # V on the side of a comparison a better V keeps true
        left, right = ((["<", "<="], [">", ">="]) if func == "min"
                       else ([">", ">="], ["<", "<="]))
        negate = {"<": ">=", "<=": ">", ">": "<=", ">=": "<"}
        flip = {"<": ">", "<=": ">=", ">": "<", ">=": "<="}

        def atom(name, keys, value):
            return "%s(%s)" % (name, ", ".join(keys[:idx] + [value]
                                               + keys[idx:]))

        def edb(bound):
            name, ar = rng.choice(self.EDB)
            args = [rng.choice(self.VARS) if rng.random() < 0.85
                    else rng.choice(self.DOMAIN) for _ in range(ar)]
            bound += [a for a in args if a in self.VARS]
            return "%s(%s)" % (name, ", ".join(args))

        def keys(bound):
            return [rng.choice(bound) if bound and rng.random() < 0.8
                    else rng.choice(self.DOMAIN) for _ in range(arity - 1)]

        rules, reference = [], []

        def add(name, head, value, body, read=None):
            rules.append("%s :- %s." % (
                atom(name, head, "%s(%s)" % (func, value)),
                ", ".join(([atom(read, ks, "V")] if read else []) + body)))
            reference.append("%s :- %s." % (
                atom(name + "all", head, value),
                ", ".join(([atom(read + "all", ks, "V")] if read else [])
                          + body)))

        for name in names:
            for _ in range(rng.randint(1, 2)):
                bound = []
                body = [edb(bound) for _ in range(rng.randint(1, 2))]
                if not bound:
                    continue
                if rng.random() < 0.3:
                    pred, ar = rng.choice(self.EDB)
                    body.append("not %s(%s)" % (pred, ", ".join(
                        rng.choice(bound) for _ in range(ar))))
                add(name, keys(bound), rng.choice(bound), body)
        # two names: m reads n and n reads m, so they recurse together
        reads = [(n, r) for n, r in zip(names, names[::-1])] + [
            (rng.choice(names), rng.choice(names))
            for _ in range(rng.randint(0, 1) + 2 - len(names))]
        for name, read in reads:
            bound = []
            ks = [rng.choice(self.VARS) for _ in range(arity - 1)]
            bound += ks
            body = [edb(bound) for _ in range(rng.randint(0, 1))]
            others = sorted(set(bound))
            if rng.random() < 0.5:
                other = (rng.choice(others) if others and rng.random() < 0.6
                         else rng.choice(self.DOMAIN))
                body.append("V %s %s" % (rng.choice(left), other)
                            if rng.random() < 0.5 else
                            "%s %s V" % (other, rng.choice(right)))
            head = keys(others)
            if others and rng.random() < 0.3:
                # a test on the wrong side, made monotone by its partner
                w = rng.choice(others)
                op = rng.choice(right)
                for test in ("V %s %s" % (op, w), "V %s %s" % (
                        negate[op], w) if rng.random() < 0.5 else
                        "%s %s V" % (w, flip[negate[op]])):
                    add(name, head, rng.choice(["V", w]), body + [test],
                        read)
                continue
            value = (rng.choice(others) if others and rng.random() < 0.4
                     else "V")
            add(name, head, value, body, read)
        ks = ["K%d" % j for j in range(arity - 1)]
        for name in names:
            reference.append("%s :- %s." % (atom(name, ks, "%s(V)" % func),
                                            atom(name + "all", ks, "V")))
        # read from outside, the value position bound or not
        read = [rng.choice(self.VARS + self.DOMAIN) for _ in range(arity)]
        bound = [a for a in read if a in self.VARS] or None
        head = rng.choice(bound) if bound else rng.choice(self.DOMAIN)
        if read[idx] in self.VARS and rng.random() < 0.6:
            head = read[idx]    # the value: a stale one would show
        reader = "t1(%s) :- m(%s)." % (head, ", ".join(read))
        return rules + [reader], reference + [reader], [
            (name, arity) for name in names] + [("t1", 1)]

    def test_answer_subsumption_matches_folding_every_value(self):
        # recursion through min or max: a lattice table keeps only its
        # best answer per group, and must come out as the stratified
        # program that derives every value and folds once at the end
        # does, in both tabled engines, before and after an update
        rng = random.Random(20261101)
        for i in range(self.iterations(300)):
            rules, reference, idb = self._lattice_program(rng)
            text = "\n".join(self._facts(rng) + rules)
            clauses = parse(text)
            atoms = [self._query(rng, idb)] + [
                Atom(name, tuple(Var("X%d" % j) for j in range(arity)))
                for name, arity in idb]
            # the reader first, sometimes, so m is still incomplete
            rng.shuffle(atoms)
            engines = [TabledEngine(clauses), SLGEngine(clauses),
                       SLGEngine(clauses, True)]
            script = None
            for _round in range(2):
                facts = [str(c) for c in clauses if not c.body]
                expected = run_program("\n".join(facts + reference))
                for engine in engines:
                    with self.subTest(iteration=i, program=text,
                                      update=script, engine=engine):
                        for atom in atoms:
                            found = engine.query(atom)
                            if isinstance(engine, SLGEngine):
                                self.assertEqual(found[1], set())
                                found = found[0]
                            self.assertEqual(found, set(match_answers(
                                atom, expected.rels.get(atom.pred, ()))),
                                "query %s" % atom)
                        self.assert_explanations_hold(engine)
                script, text = self._update(rng, clauses)
                clauses = parse(text)
                for j, engine in enumerate(engines):
                    engine.apply(script, lazy=j == 1)   # one of each

    def test_slg_matches_the_well_founded_model_on_random_programs(self):
        # negation anywhere, recursion through it included: most of
        # these programs are unstratified, and some have undefined
        # answers.  SLG must return semantics.py's model, true and
        # undefined alike, for every query.
        rng = random.Random(20261029)
        for i in range(self.iterations(300)):
            idb = [(name, rng.choice([1, 2])) for name in ("s1", "s2", "t1")]
            rules = [self._rule(rng, name, arity, self.EDB + idb,
                                self.EDB + idb)
                     for name, arity in idb for _ in range(rng.randint(1, 3))]
            text = "\n".join(self._facts(rng) + rules)
            clauses = parse(text)
            true, undefined = well_founded(clauses)
            # variant and subsumptive tabling must give the same model,
            # and so must a table space repaired after an update
            engines = [SLGEngine(clauses), SLGEngine(clauses, True)]
            atoms = [self._query(rng, idb)] + [
                Atom(name, tuple(Var("X%d" % j) for j in range(arity)))
                for name, arity in idb]
            script = None
            if rng.random() < 0.5:
                for engine in engines:
                    for atom in atoms:
                        engine.query(atom)
                script, text = self._update(rng, clauses)
                true, undefined = well_founded(parse(text))
                for j, engine in enumerate(engines):
                    engine.apply(script, lazy=j == 1)   # one of each
            for atom in atoms:
                for engine in engines:
                    with self.subTest(iteration=i, program=text,
                                      update=script, query=str(atom),
                                      subsumptive=engine.subsumptive):
                        self.assertEqual(engine.query(atom), (
                            set(match_answers(atom, {a for p, a in true
                                                     if p == atom.pred})),
                            set(match_answers(atom, {a for p, a in undefined
                                                     if p == atom.pred}))))
                        self.assert_tables_settled(engine)
                        self.assert_explanations_hold(engine)

    def assert_explanations_hold(self, engine):
        """What explain() reads, checked for every answer of every live
        table: each derivation is an instance of its clause, with each
        positive premise an answer (true ones for a true answer), each
        `not` on a non-answer (or, for an undefined one, a non-true
        answer), each comparison true; and following premises the way
        explain() does never leads a true answer back to itself."""
        proofs = engine._proofs()
        edges = []
        for (pred, tup), (status, derivations) in proofs.items():
            ok = ("true", "bettered") if status != "undefined" else (
                "true", "bettered", "undefined")
            for tick, (head, body), s in derivations:
                if not body:
                    self.assertIn((head, ()), engine.by_pred[pred, len(tup)])
                    continue
                if body[0].atom.pred in engine.sources:
                    continue              # a fold, of a complete table
                self.assertEqual(Engine.instantiate(head, s), tup)
                for lit in body:
                    ground = (lit.atom.pred, Engine.instantiate(lit.atom, s))
                    if is_comparison(lit):
                        self.assertTrue(holds(lit.atom, s), (pred, tup, lit))
                    elif lit.negated:
                        self.assertNotIn(
                            proofs.get(ground, ("false",))[0],
                            ok[:1] if status == "undefined"
                            else ("true", "undefined"), (pred, tup, lit))
                    else:
                        self.assertIn(proofs[ground][0], ok, (pred, tup, lit))
                        if status != "undefined":
                            edges.append(((pred, tup, tick), ground + (
                                engine._premise(proofs[ground][1])[0],),
                                False))
        nodes = {a for e in edges for a in e[:2]}
        scc = _tarjan(nodes, edges)
        self.assertEqual(len(set(scc.values())), len(nodes))
        self.assertFalse([e for e in edges if e[0] == e[1]])

    def assert_tables_settled(self, engine):
        """What simplification promises of every finished table, beyond
        the answers: no condition contains another, and every literal
        left in one is still undecided."""
        for key, answers in engine.tables.items():
            for tup, conds in answers.items():
                for cond in conds:
                    self.assertFalse(any(c < cond for c in conds),
                                     (key, tup, conds))
                    self.assertTrue(all(engine._value(lit) is None
                                        for lit in cond), (key, tup, cond))

    def test_incremental_matches_recompute_under_random_updates(self):
        rng = random.Random(20260824)
        for i in range(self.iterations(40)):
            text, _idb = self._program(rng, negation=False, aggregates=False)
            clauses = parse(text)
            rules = [c for c in clauses if c.body]
            base = {(c.head.pred, tuple(a.value for a in c.head.args))
                    for c in clauses if not c.body}
            inc = IncrementalEngine(text)
            bf = IncrementalEngine(text)
            for step in range(rng.randint(3, 10)):
                name, arity = rng.choice(self.EDB)
                tup = tuple(rng.choice(self.DOMAIN) for _ in range(arity))
                fact = format_fact(name, tup)
                deleting = (name, tup) in base and rng.random() < 0.5
                with self.subTest(iteration=i, step=step, program=text,
                                  op=("delete" if deleting else "insert"),
                                  fact=fact):
                    if deleting:
                        inc.delete(fact)
                        bf.delete(fact, strategy="bf")
                        base.discard((name, tup))
                    else:
                        inc.insert(fact)
                        bf.insert(fact)
                        base.add((name, tup))
                    fresh = Engine(Program(list(rules)))
                    for pred, t in base:
                        fresh.rels[pred].add(t)
                    fresh.run()
                    reference = {p: set(ts)
                                 for p, ts in fresh.rels.items() if ts}
                    self.assertEqual(
                        {p: set(ts) for p, ts in inc.rels.items() if ts},
                        reference)
                    self.assertEqual(
                        {p: set(ts) for p, ts in bf.rels.items() if ts},
                        reference)
