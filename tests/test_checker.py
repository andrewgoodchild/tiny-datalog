"""Answers checked by the program proved right in proofs/Checker.lean.

It has to be built first (`cd proofs && lake build`), and without it most
of these are skipped.  TINY_DATALOG_CHECKER=1 makes its absence a failure,
as in the CI job that builds it."""

import copy
import importlib.util
import math
import os
import random
import unittest

from tests import test_differential
from tests.helpers import HERE, load
from tiny_datalog.core import DatalogError, parse, split_constraints
from tiny_datalog.database import Database
from tiny_datalog.datalog import run_program
from tiny_datalog.engines import ENGINES
from tiny_datalog.semantics import stable_models

spec = importlib.util.spec_from_file_location(
    "check", os.path.join(HERE, "proofs", "check.py"))
check = importlib.util.module_from_spec(spec)
spec.loader.exec_module(check)

# an instance: the class here would have its tests run a second time
FUZZ = test_differential.DifferentialFuzzTests()

PATHS = """path(X, Y) :- edge(X, Y).
path(X, Z) :- path(X, Y), edge(Y, Z).
"""


def derived(clauses, name="seminaive"):
    return check.all_answers(ENGINES[name](clauses), clauses)


def random_program(rng):
    return parse(FUZZ._program(rng)[0])


def random_sums(rng):
    """A program of aggregates over numbers: grouped by nothing, by a
    constant, by the value itself, of a join, and of one another."""
    pick = rng.choice([
        lambda: rng.randint(-5, 5),
        lambda: rng.randint(-10 ** 25, 10 ** 25),
        lambda: rng.choice([0.1, 0.2, 0.3, 19.99, -0.7, 1.0, 3]),
        lambda: rng.uniform(-1, 1) * 2.0 ** rng.randint(-60, 40)])
    facts = ["pay(%s, %s, %r)." % (rng.choice("abc"), rng.choice("wxyz"),
                                   pick()) for _ in range(rng.randint(0, 9))]
    facts += ["dull(%s)." % rng.choice("wxyz")]
    rules = [
        "total(P, sum(A)) :- pay(P, _, A).",
        "all(sum(A), money) :- pay(_, _, A).",
        "kept(P, sum(A)) :- pay(P, C, A), not dull(C), A > 0.",
        "rows(P, count(A)) :- pay(P, _, A).",
        "pairs(count(P), P) :- pay(P, _, A), pay(P, _, B), A < B.",
        "self(A, count(A)) :- pay(_, _, A).",
        "low(P, min(A)) :- pay(P, _, A). low(none, max(A)) :- pay(_, A, _).",
        "low(P, A) :- pay(P, w, A).",
        "best(max(T)) :- total(_, T). top(P) :- total(P, T), best(T).",
        "word(C, max(P)) :- pay(P, C, _)."]
    needed = [r for r in rules if "best" in r or r.startswith("total")]
    rest = [r for r in rules if r not in needed]
    return parse("\n".join(facts + needed + rng.sample(rest, 4)))


class OrderTests(unittest.TestCase):
    """The reasons, which need no Lean."""

    def test_each_fact_comes_after_those_it_needs(self):
        clauses = parse(PATHS + "edge(a, b). edge(b, c). edge(c, a).")
        answers = derived(clauses)
        reasons = check.order(clauses, answers)
        place = {fact: i for i, fact in enumerate(reasons)}
        self.assertEqual(len(place), 12)
        for (pred, tup), (k, s) in reasons.items():
            for lit in clauses[k].body:
                before = lit.atom.pred, check._fill(lit.atom, s)
                self.assertLess(place[before], place[pred, tup])

    def test_facts_that_only_prove_each_other_get_no_reason(self):
        clauses = parse("p :- q. q :- p. r.")
        reasons = check.order(clauses, {"p": {()}, "q": {()}, "r": {()}})
        self.assertEqual(list(reasons), [("r", ())])

    def test_what_is_not_covered_is_refused_by_name(self):
        clauses = parse(load("widest.dl"))
        with self.assertRaisesRegex(check.Uncovered, "stratified"):
            check.claim(clauses, {})
        # 2 ** 53 + 1 is no float: fsum rounds it before it adds
        for text in ("p(9007199254740993). p(0.5).",
                     "p(9007199254740992). p(1.0)."):
            clauses = parse(text + " n(sum(X)) :- p(X).")
            with self.assertRaisesRegex(check.Uncovered, "rounded"):
                check.claim(clauses, derived(clauses))

    def test_an_aggregate_comes_before_what_reads_it(self):
        clauses = parse("p(1). p(2). n(count(X)) :- p(X). big :- n(2).")
        reasons = list(check.order(clauses, derived(clauses)))
        self.assertLess(reasons.index(("n", (2,))), reasons.index(("big", ())))


@unittest.skipUnless(os.path.exists(check.BINARY)
                     or os.environ.get("TINY_DATALOG_CHECKER"),
                     "the Lean checker is not built (proofs/README.md)")
class CheckerTests(unittest.TestCase):

    @classmethod
    def setUpClass(cls):
        cls.checker = check.Checker()
        cls.addClassCleanup(cls.checker.__exit__)

    def verdict(self, text, answers=None):
        clauses = parse(text) if isinstance(text, str) else text
        return self.checker.check(
            clauses, derived(clauses) if answers is None else answers)

    def all_right(self, clauses, name):
        """The verdict on an engine's answers and counterexamples."""
        engine = ENGINES[name](clauses)
        return self.checker.check(clauses, check.all_answers(engine, clauses),
                                  engine.counterexamples())

    def test_every_engine_on_programs_of_the_course(self):
        for name in ("family", "reachability", "same-generation", "even-odd",
                     "tweety", "lending", "access", "points-to", "taint",
                     "left-recursive", "bounded-arithmetic", "triangles",
                     "kg", "spending", "packages", "employment",
                     "employment-bitemporal", "kg-sameas",
                     "lending-checked", "lending-draft2-checked", "memory"):
            clauses = parse(load(name + ".dl"))
            for engine in ENGINES:
                with self.subTest(program=name, engine=engine):
                    self.assertEqual(self.all_right(clauses, engine), "right")

    def test_every_engine_on_random_programs(self):
        rng = random.Random(31)
        for _ in range(FUZZ.iterations(60)):
            clauses = random_program(rng)
            for engine in ENGINES:
                with self.subTest(engine=engine,
                                  program="\n".join(map(str, clauses))):
                    self.assertEqual(self.all_right(clauses, engine), "right")

    def test_one_fact_more_or_less_is_never_right(self):
        """There is one right set of answers, so any other is refused."""
        rng = random.Random(32)
        refused = 0
        for _ in range(FUZZ.iterations(300)):
            clauses = random_program(rng)
            answers = derived(clauses)
            facts = [(p, t) for p, ts in sorted(answers.items())
                     for t in sorted(ts)]
            wrong = copy.deepcopy(answers)
            if facts and rng.random() < 0.5:
                pred, tup = rng.choice(facts)
                wrong[pred].remove(tup)
            else:
                pred, arity = rng.choice(sorted(
                    check.validate(clauses, constraints=True).items()))
                wrong[pred].add(tuple(rng.choice("abcd")
                                      for _ in range(arity)))
            if wrong == answers:
                continue
            refused += 1
            with self.subTest(program="\n".join(map(str, clauses))):
                self.assertRegex(self.verdict(clauses, wrong), "^no: ")
        self.assertGreater(refused, 100)

    def test_every_engine_on_random_sums(self):
        rng = random.Random(34)
        for _ in range(FUZZ.iterations(60)):
            clauses = random_sums(rng)
            for engine in ENGINES:
                if not ENGINES[engine].handles(clauses):
                    continue            # sql has integers of 64 bits
                with self.subTest(engine=engine,
                                  program="\n".join(map(str, clauses))):
                    self.assertEqual(self.all_right(clauses, engine), "right")

    def test_the_nearest_wrong_value_is_refused(self):
        """An aggregate one off, or off by the last digit of a float."""
        rng = random.Random(35)
        refused = 0
        for _ in range(FUZZ.iterations(150)):
            clauses = random_sums(rng)
            answers = derived(clauses)
            facts = [(c.head.pred, t) for c in clauses
                     if check.aggregate_of(c.head)
                     for t in sorted(answers[c.head.pred], key=repr)]
            if not facts:
                continue
            pred, tup = rng.choice(facts)
            i = rng.choice([i for i, v in enumerate(tup)
                            if not isinstance(v, str)] or [None])
            if i is None:
                continue
            v = tup[i]
            near = (v + rng.choice([-1, 1]) if isinstance(v, int)
                    else math.nextafter(v, rng.choice([-math.inf, math.inf])))
            answers[pred].remove(tup)
            answers[pred].add(tup[:i] + (near,) + tup[i + 1:])
            if answers == derived(clauses):
                continue
            refused += 1
            with self.subTest(program="\n".join(map(str, clauses)),
                              was=(pred, tup), now=near):
                self.assertRegex(self.verdict(clauses, answers), "^no: ")
        self.assertGreater(refused, 100)

    def test_a_group_is_whole_and_counts_each_solution_once(self):
        text = "pay(a, x, 5). pay(a, y, 5). pay(b, x, 1). " \
            "total(P, sum(A)) :- pay(P, _, A)."
        self.assertEqual(self.verdict(text), "right")
        for wrong, says in (
                ({("a", 5), ("b", 1)}, "nothing older gives total\\(a, 5"),
                ({("a", 10)}, "missing from total/2"),
                ({("a", 10), ("b", 1), ("c", 0)}, "gives total\\(c, 0")):
            answers = {**derived(parse(text)), "total": wrong}
            self.assertRegex(self.verdict(text, answers), says)

    def test_no_group_no_answer(self):
        text = "n(count(X)) :- p(X), X > 1. p(1)."
        self.assertEqual(self.verdict(text), "right")
        self.assertRegex(self.verdict(text, {"p": {(1,)}, "n": {(0,)}}),
                         "^no: nothing older")

    def test_a_string_among_the_numbers(self):
        # every engine stops with an error, so any answers are wrong ones
        text = "p(1). p(a). n(%s(X)) :- p(X)."
        for func, value in ("sum", 1), ("min", 1), ("max", "a"):
            for claimed in {(value,)}, set():
                self.assertRegex(
                    self.verdict(text % func, {"p": {(1,), ("a",)},
                                               "n": claimed}), "^no: ")

    def test_a_counterexample_more_or_less_is_refused(self):
        rng = random.Random(36)
        refused = kept = 0
        for _ in range(FUZZ.iterations(300)):
            clauses = random_program(rng)
            constraints = [c for c in clauses if c.constraint]
            if not constraints:
                continue
            engine = ENGINES["seminaive"](clauses)
            answers = check.all_answers(engine, clauses)
            found = engine.counterexamples()
            kept += not found
            if found and rng.random() < 0.5:
                (c, some), = found
                some = list(some)
                some.remove(rng.choice(some))
                wrong = [(c, some)]
            else:
                c, = constraints
                some = list(dict(found).get(c, ()))
                new = {a.name: rng.choice("abcd") for lit in c.body
                       for a in lit.atom.args if isinstance(a, check.Var)}
                if new in some:
                    continue
                wrong = [(c, some + [new])]
            refused += 1
            with self.subTest(program="\n".join(map(str, clauses))):
                self.assertEqual(
                    self.checker.check(clauses, answers, found), "right")
                self.assertEqual(
                    self.checker.check(clauses, answers, wrong),
                    "no: the counterexamples of constraint 1 are not as listed")
        self.assertGreater(refused, 80)
        self.assertGreater(kept, 20)

    def test_which_constraint_is_wrong(self):
        clauses = parse("p(1). p(2). q :- p(3). :- p(X), X > 5. :- p(_). "
                        ":- not q, p(1). :- p(X), p(Y), X < Y.")
        answers = derived(clauses)
        found = ENGINES["seminaive"](clauses).counterexamples()
        self.assertEqual([len(some) for _c, some in found], [2, 1, 1])
        self.assertEqual(self.checker.check(clauses, answers, found), "right")
        for i, k in enumerate((2, 3, 4)):
            self.assertRegex(
                self.checker.check(clauses, answers, found[:i] + found[i+1:]),
                "constraint %d are not as listed" % k)

    def test_constraints_are_checked_only_if_reported(self):
        self.assertEqual(self.verdict("p(1). :- p(X)."), "right")
        clauses = parse("p(1). :- p(X).")
        self.assertRegex(self.checker.check(clauses, derived(clauses), []),
                         "^no: the counterexamples")

    def test_what_a_refusal_says(self):
        text = PATHS + "edge(a, b). edge(b, c)."
        answers = derived(parse(text))
        answers["path"].remove(("a", "c"))
        self.assertEqual(self.verdict(text, answers),
                         "no: an answer is missing from path/2")
        answers["path"] |= {("a", "c"), ("c", "a")}
        self.assertEqual(self.verdict(text, answers),
                         "no: nothing older gives path(c, a)")

    def test_two_facts_cannot_vouch_for_each_other(self):
        # after edge(a, b) went: lesson 30's example
        text = PATHS + "edge(b, c). edge(c, b)."
        answers = derived(parse(text))
        answers["path"] |= {("a", "b"), ("a", "c")}
        self.assertRegex(self.verdict(text, answers), "^no: nothing older")

    def test_values_mean_the_same_on_both_sides(self):
        values = ["1", "1.0", "0.1", "-2", "-2.5", "1e300", "0", "-0.0",
                  str(2 ** 80), str(2 ** 80 + 1), "3", "0.30000000000000004"]
        text = "".join("n(%s). " % v for v in values)
        self.assertEqual(self.verdict(
            text + "less(X, Y) :- n(X), n(Y), X < Y. "
            "most(X, Y) :- n(X), n(Y), X >= Y. "
            "same(X) :- n(X), X = 1. other(X) :- n(X), X != 1.0. "
            "low(X) :- n(X), X <= 0.1. high(X) :- n(X), 3 < X."), "right")
        words = ["a", "'B'", "'a b'", "'it is \"so\"'", "'é'", "'z'", "'日本'",
                 "'😀'", "'\uffee'", "''", "'a\\\\n'", "'1'"]
        text = "".join("s(%s). " % w for w in words)
        self.assertEqual(self.verdict(
            text + "s(1). less(X, Y) :- t(X), t(Y), X < Y. t(X) :- s(X), "
            "X != 1. most(X, Y) :- t(X), t(Y), X >= Y."), "right")

    def test_a_body_without_positive_literals(self):
        self.assertEqual(self.verdict("p :- not q. r(a) :- 1 < 2. "
                                      "s :- 2 < 1. t(b) :- not p. "), "right")

    def test_answers_a_database_has_repaired(self):
        rng = random.Random(33)
        rules = PATHS + ("far(X, Y) :- path(X, Y), not edge(X, Y). "
                         "end(X) :- path(_, X), not start(X). "
                         "start(X) :- edge(X, _).")
        db = Database(rules=rules)
        self.addCleanup(db.close)
        edges = set()
        for _ in range(60):
            e = rng.choice("abcdefg"), rng.choice("abcdefg")
            (db.retract if e in edges else db.add)({"edge": [e]})
            edges ^= {e}
            clauses = parse(rules + "".join("edge(%s, %s). " % e
                                            for e in sorted(edges)))
            self.assertEqual(self.verdict(clauses, {
                p: db.relation(p) for p in ("edge", "path", "far", "end",
                                            "start")}), "right")

    def test_stable_models(self):
        """Not stratified, so there may be several, and each is called
        stable and not right."""
        text = load("win.dl") + "a(X) :- m(X), not b(X). " \
            "b(X) :- m(X), not a(X). m(1). m(2)."
        clauses, _ = split_constraints(parse(text))
        models = stable_models(clauses)
        self.assertGreater(len(models), 1)
        for model in models:
            answers = {}
            for pred, tup in model:
                answers.setdefault(pred, set()).add(tup)
            self.assertEqual(self.verdict(clauses, answers), "stable")
            answers["m"] = {(1,)}
            self.assertRegex(self.verdict(clauses, answers), "^no: ")

    def test_a_wrong_reason_is_not_believed(self):
        """Right answers can be refused, if the reasons are bad."""
        text = PATHS + "edge(a, b). edge(b, c)."
        clauses = parse(text)
        real = check.order
        self.addCleanup(setattr, check, "order", real)

        def backwards(rules, answers):
            return dict(reversed(list(real(rules, answers).items())))

        def one_rule(rules, answers):
            return {f: (0, s) for f, (_k, s) in real(rules, answers).items()}

        for lie in backwards, one_rule:
            check.order = lie
            with self.subTest(lie=lie.__name__):
                self.assertRegex(self.verdict(clauses), "^no: nothing older")

    def test_a_program_that_is_cut_off(self):
        with check.Checker() as broken:
            broken.process.stdin.write('{"rules": 3}\n')
            broken.process.stdin.flush()
            self.assertRegex(broken.process.stdout.readline(), "^error")


if __name__ == "__main__":
    unittest.main()
