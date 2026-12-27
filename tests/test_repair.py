"""Stored answers kept right (lesson 30): a repair ends where evaluating
from nothing would, and a transaction that breaks a constraint is undone."""

import random
import re
import unittest
from collections import Counter

from tiny_datalog.core import DatalogError, format_atom, parse
from tiny_datalog.database import Database, Refused
from tiny_datalog.database.evaluate import Evaluator
from tiny_datalog.database.repair import Repair
from tiny_datalog.datalog import Engine, Program
from tests.helpers import load, run_cli
from tests.test_database import (
    PATHS, DatabaseCase, evaluated, random_programs)
from tests.test_joins import exercise

LEFT_PATHS = """
path(X, Y) :- edge(X, Y).
path(X, Z) :- path(X, Y), edge(Y, Z).
"""


def found_in(violations):
    return {(str(c), tuple(sorted(s.items()))) for c, found in violations
            for s in found}


def broken(source):
    """The violations as a set, or None if a comparison is refused."""
    try:
        return found_in(source.violations())
    except DatalogError:
        return None


class Case:
    """A random program, its facts kept in a store and in a set, so that
    an ordinary engine can say what the store should answer."""

    def __init__(self, rng, text, constraints=0):
        clauses = parse(text)
        self.rng = rng
        self.rules = [c for c in clauses
                      if c.body or c.head.pred not in ("p", "q", "r")]
        self.arity = {atom.pred: len(atom.args) for c in clauses for atom in
                      [c.head] * (not c.constraint)
                      + [lit.atom for lit in c.body]
                      if atom.pred[0].isalpha()}
        self.preds = sorted(self.arity)
        self.values = [a.value for c in clauses if not c.body
                       for a in c.head.args] or ["a"]
        for _ in range(constraints):
            one, two = rng.choice(self.preds), rng.choice(self.preds)
            self.rules += parse(":- %s(%s), %s%s(%s)." % (
                one, ", ".join("X" * self.arity[one]),
                rng.choice(["", "not "]),
                two, ", ".join("X" * self.arity[two])))
        self.facts = set()
        self.db = Database(rules="\n".join(map(str, self.rules)))
        self.source = None

    def map_a_table(self):
        """Read one input predicate from a table of the application's."""
        derived = {c.head.pred for c in self.rules}
        inputs = [p for p in self.preds if p not in derived]
        if inputs:
            self.source = self.rng.choice(inputs)
            cols = self.columns(self.source)
            self.db.connection.execute("CREATE TABLE source (%s)"
                                       % ", ".join(cols))
            self.db.use_table(self.source, "source", cols)

    def columns(self, pred):
        return ["x%d" % i for i in range(self.arity[pred])]

    def change(self, facts, only=None):
        """Add or retract one random fact, in the store and in `facts`."""
        stated = sorted((f for f in facts if only in (None, f[0])), key=repr)
        if stated and self.rng.random() < 0.45:
            pred, tup = fact = self.rng.choice(stated)
            facts.discard(fact)
            if pred == self.source:
                self.db.connection.execute(
                    "DELETE FROM source WHERE " + " AND ".join(
                        c + " IS ?" for c in self.columns(pred)), tup)
            else:
                self.db.retract({pred: [tup]})
            return
        pred = only or self.rng.choice(self.preds)
        tup = tuple(self.rng.choice(self.values)
                    for _ in range(self.arity[pred]))
        facts.add((pred, tup))
        if pred == self.source:
            self.db.connection.execute("INSERT INTO source VALUES (%s)"
                                       % ", ".join("?" * len(tup)), tup)
        else:
            self.db.add({pred: [tup]})

    def engine(self, facts):
        """An engine with these facts, or None if it refuses them."""
        return evaluated(Engine, self.rules + parse("\n".join(
            format_atom(*f) + "." for f in facts)))[0]


class RepairTests(DatabaseCase):

    def test_a_repair_ends_where_evaluation_would(self):
        # negation, aggregates, recursion, facts stated for derived
        # predicates, a source table: whatever the fuzzer thinks of
        rng, seen = random.Random(30), Counter()
        for text in random_programs(301, 120):
            case = Case(rng, text)
            self.addCleanup(case.db.close)
            if rng.random() < 0.5:
                case.map_a_table()
            history = []
            for _ in range(7):
                for _ in range(rng.choice([1, 1, 2, 5])):
                    case.change(case.facts)
                history.append(sorted(case.facts, key=repr))
                if rng.random() < 0.15:
                    continue                # let some changes pile up
                with self.subTest(program=text, history=history):
                    self.same_as_an_engine(case, seen)
        self.assertGreater(seen["repaired"], 500)
        self.assertGreater(seen["refused"], 10)
        self.assertGreater(seen["proofs"], 500)

    def same_as_an_engine(self, case, seen):
        engine = case.engine(case.facts)
        if engine is None:
            seen["refused"] += 1
            with self.assertRaises(DatalogError):
                case.db.refresh()
            return
        for pred in case.preds:
            self.assertEqual(case.db.relation(pred),
                             engine.rels.get(pred, set()), pred)
        self.assertEqual(broken(case.db), broken(engine))
        if isinstance(case.db.evaluation, Repair):
            seen["repaired"] += 1
            # the stamps must still lead every proof back to stated facts
        for pred in sorted(engine.program.idb):
            for tup in sorted(engine.rels.get(pred, ()), key=repr)[:3]:
                steps = case.db.proof(format_atom(pred, tup))
                stated = {(s.pred, s.args) for s in steps if s.rule is None}
                self.assertLessEqual(stated, case.facts | {
                    (c.head.pred, tuple(a.value for a in c.head.args))
                    for c in case.rules if not c.body})
                seen["proofs"] += 1

    def test_dense_graphs_where_most_facts_have_many_proofs(self):
        # random programs seldom need a fact proved again; these do
        rules = ("reach(X, Y) :- path(X, Y), not blocked(Y)."
                 "degree(X, count(Y)) :- reach(X, Y)."
                 "best(max(N)) :- degree(_, N)."
                 "cut(X, Y) :- node(X), node(Y), not path(X, Y).")
        rng, back = random.Random(302), 0
        for paths in (PATHS, LEFT_PATHS, "path(X, Y) :- edge(X, Y). "
                      "path(X, Z) :- path(X, Y), path(Y, Z)."):
            db = self.open(paths + rules)
            db.add({"node": list(range(9))})
            edges, blocked = set(), set()
            for step in range(60):
                for _ in range(rng.choice([1, 1, 3])):
                    e = rng.randrange(9), rng.randrange(9)
                    if e in edges or len(edges) > 22:
                        e = e if e in edges else rng.choice(sorted(edges))
                        edges.remove(e)
                        db.retract({"edge": [e]})
                    else:
                        edges.add(e)
                        db.add({"edge": [e]})
                if rng.random() < 0.2:
                    n = rng.randrange(9)
                    (db.retract if n in blocked else db.add)({"blocked": [n]})
                    blocked ^= {n}
                engine = Engine(Program(parse(paths + rules + " ".join(
                    ["node(%d)." % n for n in range(9)]
                    + ["blocked(%d)." % n for n in blocked]
                    + ["edge(%d, %d)." % e for e in edges]))))
                engine.run()
                with self.subTest(paths=paths, step=step):
                    for pred in engine.program.idb:
                        self.assertEqual(db.relation(pred),
                                         engine.rels.get(pred, set()), pred)
                    for tup in sorted(engine.rels["reach"])[::7]:
                        self.assertTrue(db.proof("reach(%d, %d)" % tup))
                if isinstance(db.evaluation, Repair):
                    back += sum(s["back"] for s in db.evaluation.stats)
        self.assertGreater(back, 100)

    def test_two_dead_facts_do_not_keep_each_other(self):
        db = self.open(PATHS)
        db.add({"edge": [("a", "b"), ("b", "c"), ("c", "b")]})
        self.assertIn(("a", "c"), db.relation("path"))
        db.retract({"edge": [("a", "b")]})
        self.assertEqual(db.relation("path"), {
            (x, y) for x in "bc" for y in "bc"})

    def test_a_fact_with_older_support_is_not_touched(self):
        db = self.open(LEFT_PATHS)
        db.add({"edge": [("a", "b"), ("b", "z"), ("z", "end"),
                         ("a", "x"), ("x", "y"), ("y", "z")]})
        db.refresh()
        db.retract({"edge": [("x", "y")]})
        db.refresh()
        (stat,) = db.evaluation.stats
        # (a, z) had a path of two edges besides, so nothing beyond it
        # was looked at
        self.assertEqual((stat["gone"], stat["back"]), (4, 0))
        self.assertIn(("a", "end"), db.relation("path"))

    def test_two_changes_may_break_one_proof(self):
        db = self.open("ok(X) :- p(X), not bad(X), not banned(X)."
                       "both(X) :- p(X), q(X).")
        db.apply("p(a). p(b). q(a).")
        self.assertEqual(db.relation("ok"), {("a",), ("b",)})
        db.apply("bad(a). banned(a). p(a)~. q(a)~. p(c).")
        self.assertEqual(db.relation("ok"), {("b",), ("c",)})
        self.assertEqual(db.relation("both"), set())
        db.apply("bad(b). banned(b).")
        self.assertEqual(db.relation("ok"), {("c",)})

    def test_a_retracted_fact_may_still_follow(self):
        db = self.open(PATHS + "n(X, count(Y)) :- path(X, Y).")
        db.add({"edge": [("a", "b")], "path": [("a", "b")],
                "n": [("a", 1)]})
        db.refresh()
        db.apply("path(a, b)~. n(a, 1)~.")
        self.assertEqual(db.relation("path"), {("a", "b")})
        self.assertEqual(db.relation("n"), {("a", 1)})
        self.assertIn("via", "".join(db.explain("path(a, b)")))
        with self.assertRaisesRegex(DatalogError, "it is derived"):
            db.apply("path(a, b)~.")

    def test_a_stated_fact_in_the_rules_text_outlives_its_copy(self):
        db = self.open("p(a). q(X) :- p(X).")
        db.add({"p": ["a"]})
        db.retract({"p": ["a"]})
        self.assertEqual(db.relation("q"), {("a",)})

    def test_only_what_changed_is_repaired(self):
        db = self.open(PATHS + "lonely(X) :- node(X), not path(X, X).")
        db.add({"edge": [(i, i + 1) for i in range(50)],
                "node": list(range(50))})
        db.refresh()
        self.assertNotIsInstance(db.evaluation, Repair)
        before = db.evaluation
        db.add({"node": [0]})                   # known already
        db.refresh()
        self.assertIs(db.evaluation, before)
        db.add({"edge": [(50, 51)]})
        db.refresh()
        self.assertEqual(db.evaluation.stats, [{
            "stratum": 1, "preds": ["path"], "new": 51, "gone": 0,
            "back": 0}])
        db.add({"edge": [(51, 49)]})            # a cycle of three
        self.assertEqual(db.relation("lonely"), {(i,) for i in range(49)})
        db.set_rules(PATHS)                     # new rules start again
        db.refresh()
        self.assertNotIsInstance(db.evaluation, Repair)

    def test_stored_changes_show_in_the_table_at_once(self):
        # views made with sql() read the stored facts by `stamp = 0`
        path = self.file()
        db = self.open(PATHS, path)
        db.add({"edge": [("a", "b")]})
        db.refresh()
        app = self.other(path)
        app.execute("CREATE VIEW all_paths AS " + db.sql("path"))
        db.apply("edge(b, c). edge(a, b)~.")
        self.assertEqual(app.execute("SELECT * FROM all_paths").fetchall(),
                         [("b", "c")])
        self.assertEqual(db.relation("path"), {("b", "c")})

    def test_a_replaced_row_is_noticed(self):
        # REPLACE fires no delete trigger, so the rows are compared
        db = self.open("q(X) :- p(X).")
        c = db.connection
        c.execute("CREATE TABLE t (id INTEGER PRIMARY KEY, x)")
        c.execute("INSERT INTO t VALUES (1, 'a'), (2, 'a'), (3, 'b')")
        db.use_table("p", "t", ["x"])
        db.refresh()
        c.execute("INSERT OR REPLACE INTO t VALUES (3, 'c')")
        self.assertEqual(db.relation("q"), {("a",), ("c",)})
        self.assertIsInstance(db.evaluation, Repair)
        c.execute("DELETE FROM t WHERE id = 1")     # its twin still says so
        before = db.evaluation
        self.assertEqual(db.relation("q"), {("a",), ("c",)})
        self.assertIs(db.evaluation, before)

    def test_a_repair_that_fails_changes_nothing(self):
        db = self.open("small(X) :- p(X), X < 5.")
        db.add({"p": [1, 9]})
        db.refresh()
        db.add({"p": ["a"]})
        for _ in range(2):
            with self.assertRaisesRegex(DatalogError, "cannot order"):
                db.query("small(X)")
        db.apply("p(a)~. p(2).")
        self.assertEqual(db.relation("small"), {(1,), (2,)})

    def test_a_file_from_before_there_were_repairs(self):
        # 0.10 kept neither the last round nor what has changed since
        path = self.file()
        with Database(path, PATHS) as db:
            db.add({"edge": [("a", "b")]})
            db.refresh()
        old = self.other(path)
        old.execute("DELETE FROM datalog_meta WHERE key NOT IN "
                    "('rules', 'stale', 'schema')")
        old.execute("INSERT INTO dl_edge VALUES ('b', 'c', 0)")
        old.execute("UPDATE datalog_meta SET value = 1 WHERE key = 'stale'")
        db = self.open(path=path)
        self.assertEqual(len(db.relation("path")), 3)
        db.add({"edge": [("c", "d")]})
        self.assertEqual(len(db.relation("path")), 6)
        self.assertIsInstance(db.evaluation, Repair)

    def test_work_counts_one_evaluation(self):
        # also for facts stated of a recursive predicate
        text = LEFT_PATHS + "path(z, a)."
        db, fresh = self.open(text), self.open(text)
        db.add({"edge": [("a", "b")]})
        db.refresh()
        for each in (db, fresh):
            each.apply("edge(b, c). edge(c, d)." if each is db else
                       "edge(a, b). edge(b, c). edge(c, d).")
            each.refresh()
        self.assertIsInstance(db.evaluation, Repair)
        self.assertEqual(db.work(), fresh.work())

    def test_the_join_starts_from_the_change(self):
        db = self.open(LEFT_PATHS + "far(X) :- node(X), not path(0, X)."
                       "ends(X, max(Y)) :- path(X, Y).")
        db.add({"edge": [(i, i + 1) for i in range(300)],
                "node": list(range(300))})
        db.refresh()
        plans = []
        real = Evaluator._run

        def spy(evaluator, sql, params):
            plans.extend(row[-1] for row in evaluator.db.execute(
                "EXPLAIN QUERY PLAN " + sql, params))
            return real(evaluator, sql, params)
        Evaluator._run = spy
        try:
            db.retract({"edge": [(298, 299)]})
            db.refresh()
        finally:
            Evaluator._run = real
        self.assertTrue(plans)
        for step in plans:
            self.assertFalse(re.match(r"SCAN (TABLE )?(dl_|t\d)", step), step)


class EnforcementTests(DatabaseCase):

    RULES = PATHS + ":- path(X, X)."

    def test_a_change_that_breaks_a_constraint_is_undone(self):
        db = self.open(self.RULES)
        db.add({"edge": [("a", "b"), ("b", "c")]})
        db.enforce()
        with self.assertRaises(Refused) as caught:
            db.add({"edge": [("c", "a")]})
        ((constraint, found),) = caught.exception.violations
        self.assertEqual(str(constraint), ":- path(X, X).")
        self.assertEqual([dict(s) for s in found],
                         [{"X": "a"}, {"X": "b"}, {"X": "c"}])
        self.assertEqual(len(db.relation("path")), 3)
        self.assertEqual(db.add({"edge": [("c", "d")]}), 1)

    def test_only_the_end_of_a_transaction_is_checked(self):
        db = self.open(self.RULES)
        db.enforce()
        with db.transaction():
            db.add({"edge": [("a", "b"), ("b", "a")]})
            self.assertEqual(len(db.violations()), 1)   # for now
            db.retract({"edge": [("a", "b")]})
        self.assertEqual(db.relation("edge"), {("b", "a")})
        with self.assertRaises(Refused):
            with db.transaction():
                with db.transaction():          # an inner one may pass
                    db.add({"edge": [("a", "b")]})
                db.query("path(a, X)")          # which settles the answers
                db.add({"edge": [("x", "y")]})
        self.assertEqual(db.relation("edge"), {("b", "a")})

    def test_a_counterexample_undone_in_time_is_not_blamed(self):
        db = self.open("p(z). :- p(X), q(X).")
        db.enforce()
        with self.assertRaises(Refused) as caught:
            with db.transaction():
                db.add({"p": ["a", "b"], "q": ["a", "b"]})
                db.refresh()
                db.retract({"q": ["a"]})
        self.assertEqual(found_in(caught.exception.violations),
                         {(":- p(X), q(X).", (("X", "b"),))})

    def test_a_comparison_in_a_constraint_still_complains(self):
        db = self.open(":- limit(X), X > 5.")
        db.enforce()
        db.add({"limit": [3]})
        with self.assertRaisesRegex(DatalogError, "cannot order"):
            db.add({"limit": ["high"]})
        self.assertEqual(db.relation("limit"), {(3,)})

    def test_the_file_remembers(self):
        path = self.file()
        with Database(path, self.RULES) as db:
            self.assertFalse(db.enforced)
            db.enforce()
        db = self.open(path=path)
        self.assertTrue(db.enforced)
        with self.assertRaises(Refused):
            db.add({"edge": [("a", "a")]})
        db.enforce(False)
        db.add({"edge": [("a", "a")]})
        with self.assertRaises(Refused):        # not while one is broken
            db.enforce()
        self.assertFalse(db.enforced)

    def test_rules_that_are_broken_already_are_refused(self):
        db = self.open(PATHS)
        db.enforce()
        db.add({"edge": [("a", "a")]})
        with self.assertRaises(Refused):
            db.set_rules(self.RULES)
        self.assertEqual(db.rules, PATHS)
        self.assertEqual(db.relation("path"), {("a", "a")})

    def test_what_another_program_broke_is_reported_not_blamed_on_us(self):
        path = self.file()
        app = self.other(path)
        app.execute("CREATE TABLE links (a, b)")
        db = self.open(self.RULES, path)
        db.use_table("edge", "links", ["a", "b"])
        db.enforce()
        app.execute("INSERT INTO links VALUES ('x', 'x')")  # nobody asked us
        self.assertEqual(len(db.violations()), 1)
        db.add({"note": ["fine"]})
        with self.assertRaises(Refused):
            with db.transaction():      # through our connection, it is ours
                db.connection.execute("INSERT INTO links VALUES ('y', 'y')")
        self.assertEqual(db.relation("edge"), {("x", "x")})

    def test_refused_exactly_when_something_new_is_broken(self):
        rng, seen = random.Random(31), Counter()
        for text in random_programs(302, 80):
            case = Case(rng, text, constraints=2)
            self.addCleanup(case.db.close)
            try:
                case.db.enforce()
            except DatalogError:
                continue
            if rng.random() < 0.4:
                case.map_a_table()
            for _ in range(8):
                with self.subTest(program=text, facts=case.facts):
                    if not self.one_transaction(rng, case, seen):
                        break
        for what, least in (("refused", 80), ("allowed", 250),
                            ("by another program", 20)):
            self.assertGreater(seen[what], least, what)

    def one_transaction(self, rng, case, seen):
        """False if the store is left with a comparison it refuses."""
        db, after = case.db, set(case.facts)
        if case.source and rng.random() < 0.25:
            case.change(after, only=case.source)    # not through Database
            case.facts = after
            seen["by another program"] += 1
            return case.engine(after) is not None \
                and broken(case.engine(after)) is not None
        before = broken(case.engine(case.facts))
        refused = None
        try:
            with db.transaction():
                for _ in range(rng.choice([1, 1, 2, 3])):
                    case.change(after)
                    if rng.random() < 0.3:
                        db.refresh()        # a question half way through
        except Refused as exc:
            refused = exc
        except DatalogError:
            refused = "a comparison"
        engine = case.engine(after)
        now = engine and broken(engine)
        if now is None:
            self.assertIsNotNone(refused)
        elif refused != "a comparison":
            blamed = found_in(refused.violations) if refused else set()
            self.assertLessEqual(now - before, blamed)
            self.assertLessEqual(blamed, now)
            seen["refused" if refused else "allowed"] += 1
        if not refused:
            case.facts = after
        engine = case.engine(case.facts)
        for pred in case.preds:
            self.assertEqual(db.relation(pred), engine.rels.get(pred, set()))
        return True


class TwoReasonsTests(DatabaseCase):
    def test_a_group_that_lost_a_member_for_two_reasons(self):
        db = self.open("left(S, count(A)) :- has(S, A), not sold(A), "
                       "not lost(A).")
        db.add({"has": [("s", "a"), ("s", "b")]})
        db.refresh()
        db.add({"sold": [("a",)], "lost": [("a",)]})    # either will do
        self.assertEqual(db.relation("left"), {("s", 1)})


class OldCounterexampleTests(DatabaseCase):
    """A counterexample there from the start is never refused, however
    often it goes and comes back in between."""

    def setUp(self):
        self.db = self.open(":- p(X), not ok(X).")
        self.db.connection.execute("CREATE TABLE t (x)")
        self.db.use_table("p", "t", ["x"])
        self.db.enforce()
        self.db.connection.execute("INSERT INTO t VALUES ('old')")

    def mend_and_break(self, name):
        self.db.add({"ok": [(name,)]})
        self.db.refresh()
        self.db.retract({"ok": [(name,)]})
        self.db.refresh()

    def test_mended_and_broken_again(self):
        with self.db.transaction():
            self.mend_and_break("old")
            self.mend_and_break("old")
        self.assertEqual(len(self.db.violations()), 1)

    def test_mended_and_broken_in_a_part_undone(self):
        with self.db.transaction():
            with self.assertRaises(KeyError), self.db.transaction():
                self.mend_and_break("old")
                raise KeyError
        self.assertEqual(len(self.db.violations()), 1)

    def test_a_new_one_mended_and_broken_is_still_new(self):
        with self.assertRaises(Refused), self.db.transaction():
            self.db.connection.execute("INSERT INTO t VALUES ('new')")
            self.db.refresh()
            self.mend_and_break("new")

    def test_the_old_one_goes_with_a_fact_not_only_under_not(self):
        self.db.add({"ok": [("fine",)]})
        with self.db.transaction():
            for change in ("DELETE FROM t", "INSERT INTO t VALUES ('old')"):
                self.db.connection.execute(change)
                self.db.refresh()


    def test_an_old_one_that_goes_for_two_reasons(self):
        db = self.open(":- p(X), q(X), not a(X), not b(X).")
        db.connection.execute("CREATE TABLE t (x)")
        db.use_table("p", "t", ["x"])
        db.add({"q": ["old"]})
        db.enforce()
        db.connection.execute("INSERT INTO t VALUES ('old')")
        with db.transaction():
            db.connection.execute("DELETE FROM t")
            db.retract({"q": ["old"]})
            db.refresh()
            db.connection.execute("INSERT INTO t VALUES ('old')")
            db.add({"q": ["old"]})
        with db.transaction():
            db.add({"a": ["old"], "b": ["old"]})
            db.refresh()
            db.retract({"a": ["old"], "b": ["old"]})
        self.assertEqual(len(db.violations()), 1)


class RepairExerciseTests(DatabaseCase):
    """Lesson 30's answers."""

    def test_1_web_without_http(self):
        db = self.open(load("packages.dl"))
        db.connection.executescript(load("packages.sql"))
        db.use_table("depends", "dependencies", ["package", "needs"])
        before = db.relation("uses")
        db.connection.execute(
            "DELETE FROM dependencies WHERE package = 'web'")
        self.assertEqual(before - db.relation("uses"), {
            ("web", "http"), ("web", "tls"), ("web", "bignum"),
            ("shop", "http")})
        self.assertEqual(db.evaluation.stats[0]["back"], 0)

    def test_2_out_and_back(self):
        db = self.open(LEFT_PATHS)
        db.add({"edge": [("a", "b"), ("a", "c"), ("c", "b")]})
        db.refresh()
        db.retract({"edge": [("a", "b")]})
        db.refresh()
        self.assertEqual(db.evaluation.stats, [{
            "stratum": 1, "preds": ["path"], "new": 0, "gone": 0,
            "back": 1}])

    def test_4_keys_and_beyond(self):
        db = self.open(exercise("30-answers.dl"))
        db.enforce()
        db.add({"runs": [("one", "shop"), ("two", "reports")]})
        for change in ("runs(one, tls).", "runs(three, nowhere).",
                       "depends(tls, shop)."):
            with self.subTest(change), self.assertRaises(Refused):
                db.apply(change)
        db.apply("runs(one, shop)~. runs(one, reports). "
                 "runs(two, reports)~. runs(two, shop).")
        self.assertEqual(db.relation("runs"),
                         {("one", "reports"), ("two", "shop")})

    def test_5_the_second_one_is_refused(self):
        path = self.file()
        ana = self.open("covered :- on_call(_). "
                        ":- hospital(_), not covered.", path)
        ana.apply("hospital(h). on_call(ana). on_call(raj).")
        ana.enforce()
        raj = self.open(path=path)
        ana.apply("on_call(ana)~.")
        with self.assertRaises(Refused):
            raj.apply("on_call(raj)~.")

    def test_6_better_and_still_refused(self):
        db = self.open("open(S, count(A)) :- exposed(S, A), "
                       "not accepted(S, A). :- open(S, N), N > 3.")
        db.connection.execute("CREATE TABLE e (s, a)")
        db.use_table("exposed", "e", ["s", "a"])
        db.enforce()
        db.connection.executemany("INSERT INTO e VALUES ('s', ?)",
                                  [(i,) for i in range(5)])
        with self.assertRaises(Refused):
            db.add({"accepted": [("s", 0)]})            # five to four
        db.add({"accepted": [("s", 0), ("s", 1)]})      # to three
        self.assertEqual(db.relation("open"), {("s", 3)})


class EnforceCommandTests(DatabaseCase):
    """database.py --enforce, on lesson 28's program."""

    def test_a_session(self):
        path = self.file()
        run = lambda *args: run_cli("database.py", "--db", path, *args)
        r = run_cli("database.py", "programs/packages.dl", "--db", path,
                    "--load", "programs/packages.sql",
                    "--table", "depends=dependencies(package, needs)",
                    "--table", "runs=services(name, package)",
                    "--table", "advisory=advisories(id, package, severity)",
                    "--enforce")
        self.assertEqual(r.returncode, 3, r.stderr)
        self.assertIn("refused: this change was not made", r.stdout)
        r = run("-u", "accepted(storefront, adv_7).", "-q", "clear(S)", "-t")
        self.assertEqual(r.returncode, 0, r.stderr)
        self.assertIn("the stored answers were repaired:", r.stdout)
        self.assertEqual(run("--enforce", "-q", "clear(S)").returncode, 0)
        r = run("-u", "accepted(storefront, adv_7)~.")
        self.assertEqual(r.returncode, 3, r.stderr)
        self.assertIn("(1 counterexample)\nrefused:", r.stdout)
        r = run("-q", "accepted(S, A)")
        self.assertIn("accepted(storefront, adv_7).", r.stdout)
        r = run("--no-enforce", "-u", "accepted(storefront, adv_7)~.")
        self.assertEqual(r.returncode, 3, r.stderr)
        self.assertNotIn("refused", r.stdout)


if __name__ == "__main__":
    unittest.main()
