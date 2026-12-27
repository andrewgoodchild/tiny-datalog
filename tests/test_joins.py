"""Making joins fast (lesson 29): which indexes, which order, how much
work, and joining one variable at a time."""

import itertools
import os
import random
import unittest
from collections import Counter

from tiny_datalog.core import DatalogError, python_facts
from tiny_datalog.database import Database
from tiny_datalog.database.evaluate import Evaluator, SQLEngine
from tiny_datalog.database.indexes import fewest_orders
from tiny_datalog.database.plan import Params
from tiny_datalog.database.work import report
from tiny_datalog.datalog import Engine, Program, parse, proof
from tiny_datalog.genericjoin import GenericJoinEngine
from tests.helpers import HERE, load, run_cli
from tests.test_database import evaluated, random_programs

TRIANGLE = "triangle(X, Y, Z) :- edge(X, Y), edge(Y, Z), edge(Z, X)."


def hub(n):
    """A ring of n spokes, each linked to a hub both ways."""
    return python_facts({"edge": [e for i in range(n) for e in (
        (i, (i + 1) % n), ("hub", i), (i, "hub"))]})


def exercise(name):
    with open(os.path.join(HERE, "exercises", name)) as fh:
        return fh.read()


class IndexTests(unittest.TestCase):

    def served(self, search, order):
        return set(order[:len(search)]) == set(search)

    def test_fewest_orders_on_every_small_problem(self):
        # against the definition, tried by brute force: every set of
        # searches over three columns, and the fewest of all orders
        subsets = [frozenset(s) for n in (1, 2, 3)
                   for s in itertools.combinations(range(3), n)]
        orders = list(itertools.permutations(range(3)))
        for n in range(len(subsets) + 1):
            for searches in itertools.combinations(subsets, n):
                got = fewest_orders(searches, 3)
                left = [s for s in searches
                        if not self.served(s, (0, 1, 2))]
                for s in left:
                    self.assertTrue(any(self.served(s, o) for o in got))
                least = next(k for k in range(4) if any(
                    all(any(self.served(s, o) for o in some) for s in left)
                    for some in itertools.combinations(orders, k)))
                self.assertEqual(len(got), least, searches)

    def test_a_match_moves_over(self):
        # {2} takes {1, 2} if it comes first, which is the only one that
        # {1} could take
        self.assertEqual(fewest_orders([{1}, {2}, {1, 2}, {2, 3}], 4),
                         [(1, 2), (2, 3)])
        self.assertEqual(fewest_orders([], 3), [])
        self.assertEqual(fewest_orders([{0}, {0, 1}], 2), [])

    def test_lesson_29s_exercise_1(self):
        self.assertEqual(fewest_orders([{1}, {1, 2}, {0}, {0, 1}], 3),
                         [(1, 2)])
        self.assertEqual(
            fewest_orders([{1}, {1, 2}, {0}, {0, 1}, {0, 2}], 3),
            [(1, 2), (0, 2)])

    def test_two_indexes_for_three_lookups(self):
        with Database(rules=load("record-subtyping.dl")) as db:
            made = [s.split("ON ")[1] for s in db.statements()
                    if s.startswith("CREATE INDEX")]
        self.assertEqual([m for m in made if "field" in m],
                         ["dl_field (c2, c3)", "dl_field (c3)"])

    def test_a_growing_relations_index_holds_the_stamp(self):
        # so that how old a fact is takes no second search
        with Database(rules="p(X, Y) :- e(X, Y)."
                            "p(X, Z) :- p(X, Y), p(Y, Z).") as db:
            db.add({"e": [(i, i + 1) for i in range(30)]})
            for sql in db.statements():
                if ":now - 1" in sql:
                    for row in db.connection.execute(
                            "EXPLAIN QUERY PLAN " + sql, {"now": 3}):
                        self.assertRegex(row[3], "COVERING|PRIMARY KEY")

    def test_every_solution_is_found_once(self):
        # a path of 100 vertices has C(100, 3) ways to be cut in two
        with Database(rules="p(X, Y) :- e(X, Y)."
                            "p(X, Z) :- p(X, Y), p(Y, Z).") as db:
            db.add({"e": [(i, i + 1) for i in range(99)]})
            work = [w for w in db.work() if w.delta]
            self.assertEqual(sum(w.found for w in work), 161700)
            self.assertEqual(sum(w.rows for w in work), 171600)
            db.set_rules("p(X, Y) :- e(X, Y). p(X, Z) :- e(X, Y), p(Y, Z).")
            work = [w for w in db.work() if w.delta]
            self.assertEqual([(w.found, w.rows) for w in work],
                             [(4851, 9801)])


class JoinOrderTests(unittest.TestCase):

    def recall(self, rules, everything=False):
        db = Database()
        self.addCleanup(db.close)
        db.connection.executescript(load("recall.sql"))
        if everything:
            db.connection.executescript(
                "DELETE FROM recalls; INSERT INTO recalls "
                "SELECT DISTINCT product, 'dye' FROM stock;")
        db.set_rules(rules)
        db.use_table("visited", "visits", ["customer", "shop"])
        db.use_table("sold", "stock", ["shop", "product"])
        db.use_table("recalled", "recalls", ["product", "reason"])
        return db

    def test_the_written_order_does_not_matter(self):
        body = ["visited(C, S)", "sold(S, P)", "recalled(P, R)"]
        for lits in itertools.permutations(body):
            with self.subTest(lits):
                db = self.recall("notify(C, R) :- %s." % ", ".join(lits))
                (work,) = db.work()
                self.assertEqual([(s.literal.atom.pred, s.rows)
                                  for s in work.steps],
                                 [("recalled", 1), ("sold", 2),
                                  ("visited", 120)])
                self.assertEqual(work.found, len(db.relation("notify")))

    def test_what_was_measured_is_forgotten(self):
        # the sizes change between refreshes, and so must the order
        db = self.recall(load("recall.dl"))
        self.assertEqual(db.work()[0].steps[0].literal.atom.pred, "recalled")
        db.connection.executescript(
            "DELETE FROM visits WHERE customer > 0; INSERT INTO recalls "
            "SELECT DISTINCT product, 'dye' FROM stock;")
        self.assertEqual(db.work()[0].steps[0].literal.atom.pred, "visited")

    def test_statistics_of_other_tables_are_left_alone(self):
        db = self.recall(load("recall.dl"))
        db.connection.execute("CREATE INDEX mine ON visits (shop)")
        db.connection.execute("ANALYZE visits")
        count = ("SELECT count(*) FROM sqlite_stat1 WHERE tbl = 'visits'")
        self.assertEqual(db.connection.execute(count).fetchone(), (1,))
        db.refresh()
        db.connection.execute("DELETE FROM stock WHERE shop = 1")
        db.refresh()
        self.assertEqual(db.connection.execute(count).fetchone(), (1,))

    def test_an_empty_relation_is_not_joined(self):
        # corner is empty in the first round, when SQLite would join the
        # two edges first
        rules = "".join(l for l in exercise("29-answers.dl").splitlines(True)
                        if not l.startswith("edge"))
        db = SQLEngine(Program(parse(rules) + hub(100)))
        db.run()
        self.assertEqual(len(db.rels["corner"]), 600)
        self.assertEqual(len(db.rels["triangle"]), 300)
        with Database(rules=rules) as db:
            db.add({"edge": [tuple(a.value for a in f.head.args)
                             for f in hub(100)]})
            self.assertLess(max(w.rows for w in db.work()), 1500)

    def test_lesson_29s_exercise_3(self):
        one = self.recall(load("recall.dl"), everything=True)
        (work,) = one.work()        # which order depends on SQLite's
        self.assertEqual(work.found, 600000)        # version; this not
        self.assertGreaterEqual(work.rows, 620000)
        two = self.recall(
            "blamed(S, R) :- sold(S, P), recalled(P, R)."
            "notify(C, R) :- visited(C, S), blamed(S, R).", everything=True)
        self.assertLess(sum(w.rows for w in two.work()), 20000)
        self.assertEqual(one.relation("notify"), two.relation("notify"))


class WorkTests(unittest.TestCase):

    def test_the_counts_are_those_of_the_run(self):
        # work() replays the rounds afterwards; here they are watched
        live = Counter()

        class Watched(Evaluator):
            def _execute(self, rule, sql, params):
                p = self.running
                lit = Params(now=self.now)
                at = [r.at for r in p.reads if r.part == "delta"]
                live[str(rule), at[0] if at else None] += self.db.execute(
                    "SELECT count(*) FROM (%s)" % p.solutions(lit), lit
                    ).fetchone()[0]
                return super()._execute(rule, sql, params)

            def check(self, p):
                self.running = p
                super().check(p)

        from tiny_datalog.database import store
        self.addCleanup(setattr, store, "Evaluator", Evaluator)
        store.Evaluator = Watched
        compared = 0
        for text in random_programs(29, 120):
            live.clear()
            try:
                db = Database(rules=text)
            except DatalogError:
                continue
            try:
                db.refresh()
            except DatalogError:
                db.close()
                continue
            with self.subTest(program=text):
                want, got = Counter(live), Counter()
                for w in db.work():
                    at = [i for i, lit in enumerate(w.rule.body)
                          if lit is w.delta]
                    got[str(w.rule), at[0] if at else None] += w.found
                self.assertEqual(+got, +want)
                compared += 1
            db.close()
        self.assertGreater(compared, 60)

    def test_a_table_read_every_round_counts_every_round(self):
        # with two edges, SQLite may start from them and not the delta
        with Database(rules="r(X) :- s(X). r(Y) :- r(X), e(X, Y)."
                            "s(0). e(0, 1). e(1, 2).") as db:
            (w,) = [w for w in db.work() if w.delta]
            first = w.steps[0]
            self.assertEqual(first.rows, 3 if first.access == "the new facts"
                             else 6)
            self.assertEqual(w.found, 2)

    def test_the_report(self):
        with Database(rules=load("triangles.dl")) as db:
            lines = report(db.work(), lambda p: len(db.relation(p)))
        self.assertEqual([" ".join(l.split()) for l in lines], [
            TRIANGLE, "180 rows edge(X, Y) all of it",
            "3,840 rows edge(Y, Z) by Y", "180 rows edge(Z, X) by Z, X",
            "180 found, for the 180 facts of triangle", ""])

    def test_a_body_of_tests_only_and_one_without_arguments(self):
        with Database(rules='on. p(a) :- not q(b). r(X) :- on, p(X), X = a.'
                            'q(c).') as db:
            found = {w.rule.head.pred: w.found for w in db.work()}
            self.assertEqual(found, {"p": 1, "r": 1})

    def test_the_command_line(self):
        r = run_cli("database.py", "programs/triangles.dl", "--work")
        self.assertEqual((r.returncode, r.stderr), (0, ""))
        self.assertIn("3,840 rows", r.stdout)
        # before anything has been evaluated, too
        r = run_cli("database.py", "programs/triangles.dl", "--statements")
        self.assertIn("INSERT OR IGNORE INTO dl_triangle", r.stdout)


class GenericJoinTests(unittest.TestCase):

    def same_run(self, clauses):
        """The same facts in the same rounds as the base engine, or the
        same kind of refusal."""
        base, refused = evaluated(Engine, clauses)
        mine, mine_refused = evaluated(GenericJoinEngine, clauses)
        self.assertEqual(base is None, mine is None, (refused, mine_refused))
        if base is None:
            self.assertEqual("cannot order" in refused,
                             "cannot order" in mine_refused)
            return False
        self.assertEqual(mine.first_seen, base.first_seen)
        self.assertEqual({p: r for p, r in mine.rels.items() if r},
                         {p: r for p, r in base.rels.items() if r})
        self.assertEqual([s["iterations"] for s in mine.stats],
                         [s["iterations"] for s in base.stats])
        self.assertEqual(self.broken(mine), self.broken(base))
        return True

    @staticmethod
    def broken(engine):
        """The violated constraints; or that one could not be checked."""
        try:
            return [(str(c), found) for c, found in engine.violations()]
        except DatalogError as exc:
            assert "cannot order" in str(exc), exc
            return "refused"

    def test_same_rounds_on_random_programs(self):
        ran = 0
        for text in random_programs(2013, 300):
            with self.subTest(program=text):
                ran += self.same_run(parse(text))
        self.assertGreater(ran, 150)

    def test_awkward_literals(self):
        for text in (
                "e(a, a). e(a, b). e(b, b). loop(X) :- e(X, X).",
                "e(a, a, b). e(a, b, a). e(b, b, b). p(X, Y) :- e(X, Y, X).",
                "e(a, b). e(b, c). from(Y) :- e(a, Y). yes :- e(a, b).",
                "e(a, b). no :- e(a, c). none(X) :- e(X, c).",
                "on. p(a). q(X) :- on, p(X). r(X) :- off, p(X). off :- no."
                "no :- p(b).",
                "p(1). p(\"1\"). q(1.0). r(X) :- p(X), q(X).",
                "p(a). p(b). q(X, Y) :- p(X), p(Y).",
                "e(a, b). e(a, c). t(count(Y)) :- e(_, Y). s(X) :- e(X, _).",
                "p(a). q(X) :- p(X), X != b, not r(X). r(b)."):
            with self.subTest(text):
                self.assertTrue(self.same_run(parse(text)))

    def test_proofs_are_inherited(self):
        clauses = parse(load("supply-chain.dl"))
        engine = GenericJoinEngine(Program(clauses))
        engine.run()
        steps = proof(engine, "exposed", ("pkg4", "cve_2026_0001"))
        self.assertEqual((steps[0].pred, steps[0].args), ("exposed",
                                         ("pkg4", "cve_2026_0001")))

    def test_the_work_grows_with_the_edges_not_their_square(self):
        tried = {}
        for n in (250, 500, 1000):
            engine = GenericJoinEngine(Program(parse(TRIANGLE) + hub(n)))
            engine.run()
            self.assertEqual(len(engine.rels["triangle"]), 3 * n)
            tried[n] = engine.tried
        self.assertEqual(tried, {n: 10 * n + 1 for n in tried})

    def test_lesson_29s_other_exercises(self):
        # 4: the two choices, as rules
        engine = GenericJoinEngine(Program(parse(exercise("29-answers.dl"))))
        engine.run()
        self.assertEqual(len(engine.rels["triangle"]), 18)
        # 5: an answer as large as the plain join's middle
        engine = GenericJoinEngine(Program(parse(
            "two(X, Z) :- edge(X, Y), edge(Y, Z).") + hub(60)))
        engine.run()
        self.assertEqual(len(engine.rels["two"]), 3721)
        # 6: no gap to close
        rule = ("diamond(A, B, C, D) :- edge(A, B), edge(B, C), edge(A, D),"
                " edge(D, C).")
        for n, facts, sql, generic in ((20, 900, 3120, 1881),
                                       (60, 7500, 26160, 15241)):
            engine = GenericJoinEngine(Program(parse(rule) + hub(n)))
            engine.run()
            self.assertEqual((len(engine.rels["diamond"]), engine.tried),
                             (facts, generic))
            with Database(rules=rule) as db:
                db.add({"edge": [tuple(a.value for a in f.head.args)
                                 for f in hub(n)]})
                self.assertEqual(db.work()[0].rows, sql)

    def test_the_engine_from_the_command_line(self):
        args = ("--trace", "--explain", "path(n1, n3)",
                "programs/reachability.dl")
        r = run_cli("datalog.py", "--engine", "generic", *args)
        base = run_cli("datalog.py", *args)
        self.assertEqual((r.returncode, r.stderr), (0, ""))
        strip = lambda out: [l for l in out.splitlines() if "ms" not in l]
        self.assertEqual(strip(r.stdout), strip(base.stdout))


if __name__ == "__main__":
    unittest.main()
