"""Datalog in a database (lesson 28): the SQL a program becomes, the
engine that runs it, and Database, which keeps rules beside the data."""

import glob
import os
import random
import sqlite3
import tempfile
import threading
import unittest

from tiny_datalog.core import DatalogError, SafetyError, format_atom
from tiny_datalog.database import Database
from tiny_datalog.database.evaluate import SQLEngine
from tiny_datalog.database.plan import literal, table_of
from tiny_datalog.database.view import single_query
from tiny_datalog.datalog import Engine, Program, explain, parse, proof
from tiny_datalog.engines import ENGINES
from tests import test_differential
from tests.helpers import HERE, load, query_atom, run_cli

PATHS = """
path(X, Y) :- edge(X, Y).
path(X, Z) :- edge(X, Y), path(Y, Z).
"""


def evaluated(engine_class, clauses):
    """(engine, None), or (None, message) if evaluation is refused."""
    engine = engine_class(Program(clauses))
    try:
        engine.run()
    except DatalogError as exc:
        return None, str(exc)
    return engine, None


def random_programs(seed, count):
    """The differential fuzzer's programs, half of them over numbers as
    well as strings: 1 and "1" are different constants, 1 and 1.0 the
    same one."""
    rng = random.Random(seed)
    for numbers in (True, False):
        maker = test_differential.DifferentialFuzzTests()
        if numbers:
            maker.DOMAIN = ["a", "b", "1", "2", '"1"', "2.5", "1.0"]
        for _ in range(count // 2):
            yield maker._program(rng, rng.random() < 0.6)[0]


class SQLEngineTests(unittest.TestCase):
    """Beyond the same answers: the same rounds."""

    def same_run(self, clauses):
        """Both engines agree on relations, on the round every fact
        arrived in, and on the statistics; or both refuse, and for the
        same reason.  True if they ran."""
        base, refused = evaluated(Engine, clauses)
        sql, sql_refused = evaluated(SQLEngine, clauses)
        self.assertEqual(base is None, sql is None, (refused, sql_refused))
        if base is None:
            self.assertEqual("cannot order" in refused,
                             "cannot order" in sql_refused)
            return False
        full = lambda e: {p: ts for p, ts in e.rels.items() if ts}
        self.assertEqual(full(sql), full(base))
        self.assertEqual(sql.first_seen, base.first_seen)
        self.assertEqual(sql._stamp, base._stamp)
        self.assertEqual([(s["stratum"], s["preds"], s["iterations"])
                          for s in sql.stats],
                         [(s["stratum"], sorted(s["preds"]), s["iterations"])
                          for s in base.stats])
        return True

    def test_same_rounds_on_the_shipped_programs(self):
        ran = 0
        slow = {"queens.dl", "supply-chain.dl", "from-start.dl"}
        for path in sorted(glob.glob(os.path.join(HERE, "programs", "*.dl"))):
            if os.path.basename(path) in slow:
                continue
            with open(path) as fh:
                try:
                    clauses = parse(fh.read())
                    Program(clauses)
                except DatalogError:
                    continue            # refused by every engine
            with self.subTest(os.path.basename(path)):
                ran += self.same_run(clauses)
        self.assertGreater(ran, 25)

    def test_same_rounds_on_random_programs(self):
        ran = refused = 0
        for text in random_programs(28, 240):
            with self.subTest(program=text):
                if self.same_run(parse(text)):
                    ran += 1
                else:
                    refused += 1
        self.assertGreater(ran, 150)
        self.assertGreater(refused, 5)      # both kinds were exercised

    def test_two_reads_of_a_growing_relation(self):
        text = ("edge(a, b). edge(b, c). edge(c, d). edge(d, a)."
                "path(X, Y) :- edge(X, Y)."
                "path(X, Z) :- path(X, Y), path(Y, Z).")
        self.assertTrue(self.same_run(parse(text)))

    def test_predicates_that_differ_only_in_case(self):
        self.assertEqual(len({table_of(p) for p in
                              ("fooBar", "foobar", "foo_bar", "fOobar")}), 4)
        engine = ENGINES["sql"](parse(
            "fooBar(a). foobar(b). both(X) :- fooBar(X). both(X) :- foobar(X)."
        ))
        self.assertEqual(engine.answers(query_atom("fooBar(X)")), {("a",)})
        self.assertEqual(engine.answers(query_atom("both(X)")),
                         {("a",), ("b",)})

    def test_text_is_data_whatever_it_looks_like(self):
        hostile = "x'); DROP TABLE dl_p; --"
        engine = ENGINES["sql"](parse(
            'p("%s"). p(select). q(X) :- p(X), X = "%s".' % (hostile,
                                                             hostile)))
        self.assertEqual(engine.answers(query_atom("q(X)")), {(hostile,)})
        self.assertEqual(len(engine.answers(query_atom("p(X)"))), 2)

    def test_an_integer_too_big_for_sqlite_is_not_handled(self):
        big, fits = "p(%d)." % 2**63, "p(%d). p(-%d)." % (2**63 - 1, 2**63)
        self.assertTrue(ENGINES["sql"].handles(parse(fits)))
        self.assertEqual(
            ENGINES["sql"](parse(fits)).answers(query_atom("p(X)")),
            {(2**63 - 1,), (-2**63,)})
        self.assertFalse(ENGINES["sql"].handles(parse(big)))
        self.assertTrue(ENGINES["seminaive"].handles(parse(big)))
        with self.assertRaisesRegex(DatalogError, "64 bits"):
            ENGINES["sql"](parse(big))
        # a sum may outgrow them on its own
        with self.assertRaisesRegex(DatalogError, "64 bits"):
            ENGINES["sql"](parse("p(%d). p(1). t(sum(X)) :- p(X)."
                                 % (2**63 - 1)))

    def test_aggregates_complain_in_the_same_words(self):
        for text in ("p(1). p(a). t(max(X)) :- p(X).",
                     "p(a). t(sum(X)) :- p(X).",
                     "p(1e308). p(1.5e308). t(sum(X)) :- p(X)."):
            with self.subTest(text):
                _, base = evaluated(Engine, parse(text))
                _, sql = evaluated(SQLEngine, parse(text))
                self.assertIsNotNone(base)
                self.assertEqual(sql, base)

    def test_a_sum_does_not_depend_on_the_order_of_a_set(self):
        # adding these left to right gives 0.6 or 0.6000000000000001
        text = "p(0.1). p(0.2). p(0.3). t(sum(X)) :- p(X)."
        for name, engine in ENGINES.items():
            with self.subTest(name):
                self.assertEqual(engine(parse(text)).answers(
                    query_atom("t(X)")), {(0.6,)})

    def test_the_join_starts_from_the_delta(self):
        # what makes it semi-naive: a round costs what is new, not what
        # is known.  SQLite picks the order; this checks what it picked
        db = Database(rules=PATHS)
        db.add({"edge": [(i, i + 1) for i in range(60)]})
        db.refresh()
        deltas = [s for s in db.statements() if ":now - 1" in s]
        self.assertEqual(len(deltas), 1)
        steps = [row[3] for row in db.connection.execute(
            "EXPLAIN QUERY PLAN " + deltas[0], {"now": 5})]
        self.assertRegex(steps[0], r"SEARCH.* t2 .*\(stamp=\?\)")
        self.assertRegex(steps[1], r"SEARCH.* t1 .*\(c2=\?\)")
        db.close()

    def test_the_engine_from_the_command_line(self):
        r = run_cli("datalog.py", "--engine", "sql", "--trace", "--explain",
                    "path(n1, n3)", "programs/reachability.dl")
        base = run_cli("datalog.py", "--trace", "--explain",
                       "path(n1, n3)", "programs/reachability.dl")
        self.assertEqual((r.returncode, r.stderr), (0, ""))
        strip = lambda out: [l for l in out.splitlines() if "ms" not in l]
        self.assertEqual(strip(r.stdout), strip(base.stdout))


class ViewTests(unittest.TestCase):
    """A predicate as one SQL query gives the engine's facts."""

    def rows(self, program, pred):
        db = sqlite3.connect(":memory:")
        try:
            # as a view, which is stricter than running the query: it
            # allows no parameters and re-parses the text
            db.execute("CREATE VIEW v AS " + single_query(program, pred))
            rows = db.execute("SELECT * FROM v").fetchall()
        finally:
            db.close()
        return [row if program.arity[pred] else () for row in rows]

    def test_views_agree_with_the_engine_on_random_programs(self):
        same = refused = 0
        for text in random_programs(82, 160):
            program = Program(parse(text))
            engine, error = evaluated(Engine, parse(text))
            if error:
                continue
            for pred in sorted(program.idb):
                with self.subTest(program=text, pred=pred):
                    try:
                        rows = self.rows(program, pred)
                    except DatalogError as exc:
                        self.assertIn("cannot be one SQL query", str(exc))
                        refused += 1
                        continue
                    except sqlite3.OperationalError as exc:
                        # compared a pair the engine never reached
                        self.assertIn("integer overflow", str(exc))
                        continue
                    self.assertEqual(set(rows), engine.rels.get(pred, set()))
                    self.assertEqual(len(rows), len(set(rows)))
                    same += 1
        self.assertGreater(same, 250)
        self.assertGreater(refused, 3)

    def test_mutual_recursion_is_fused(self):
        text = load("even-odd.dl")
        program = Program(parse(text))
        engine, _ = evaluated(Engine, parse(text))
        self.assertIn("tag", single_query(program, "even"))
        for pred in ("even", "odd"):
            self.assertEqual(set(self.rows(program, pred)),
                             engine.rels[pred])

    def test_two_recursive_reads_are_refused_with_the_rule(self):
        program = Program(parse(
            "p(X, Y) :- e(X, Y). p(X, Z) :- p(X, Y), p(Y, Z)."))
        with self.assertRaisesRegex(DatalogError, r"2 times.*p\(Y, Z\)"):
            single_query(program, "p")

    def test_a_view_fails_loudly_where_datalog_would(self):
        for rule in ("q(X) :- p(X), X < 5.", "q(max(X)) :- p(X).",
                     "q(sum(X)) :- p(X)."):
            with self.subTest(rule):
                program = Program(parse("p(1). p(a). " + rule))
                with self.assertRaisesRegex(sqlite3.OperationalError,
                                            "integer overflow"):
                    self.rows(program, "q")

    def test_literals_come_back_as_they_went(self):
        db = sqlite3.connect(":memory:")
        for value in (0, -5, 2**63 - 1, -2**63, 0.1, 1e-7, 1e10, -2.5,
                      "it's", 'say "hi"', "", "1", "é"):
            with self.subTest(value):
                got, = db.execute("SELECT " + literal(value)).fetchone()
                self.assertEqual((got, type(got)), (value, type(value)))
        db.close()


class DatabaseCase(unittest.TestCase):
    def open(self, rules=None, path=":memory:"):
        db = Database(path, rules)
        self.addCleanup(db.close)
        return db

    def file(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        return os.path.join(folder.name, "test.db")

    def other(self, path):
        """The application that owns the tables: plain sqlite3."""
        db = sqlite3.connect(path, isolation_level=None)
        self.addCleanup(db.close)
        return db


class DatabaseTests(DatabaseCase):
    """Facts and rules in a file, and the questions asked of them."""

    @staticmethod
    def broken(source):
        """What an engine or a database says about the constraints."""
        try:
            return [(str(c), sorted(map(repr, found)))
                    for c, found in source.violations()]
        except DatalogError as exc:
            return "cannot order" in str(exc)

    def test_answers_and_proofs_match_the_engine_wherever_facts_live(self):
        # each input predicate is put in the rules' text, in the store
        # or in a table, and nothing about the answers may change
        rng, proved, ran = random.Random(280), 0, 0
        for text in random_programs(281, 120):
            clauses = parse(text)
            engine, refused = evaluated(Engine, clauses)
            home = {p: rng.choice(["text", "store", "table"])
                    for p in ("p", "q", "r")}
            db = Database(rules="\n".join(
                str(c) for c in clauses
                if c.body or home.get(c.head.pred, "text") == "text"))
            try:
                for pred, arity in (("p", 2), ("q", 2), ("r", 1)):
                    rows = [tuple(a.value for a in c.head.args)
                            for c in clauses
                            if not c.body and c.head.pred == pred]
                    if home[pred] == "store" and rows:
                        db.add({pred: rows})
                    elif home[pred] == "table":
                        names = ["x", "y"][:arity]
                        db.connection.execute("CREATE TABLE t_%s (%s)" % (
                            pred, ", ".join(names)))
                        db.connection.executemany(
                            "INSERT INTO t_%s VALUES (%s)" % (
                                pred, ", ".join("?" * arity)), rows)
                        db.use_table(pred, "t_" + pred, names)
                with self.subTest(program=text, home=home):
                    if refused:
                        with self.assertRaises(DatalogError):
                            db.refresh()
                        continue
                    ran += 1
                    for pred in sorted(engine.program.arity):
                        self.assertEqual(db.relation(pred),
                                         engine.rels.get(pred, set()))
                    self.assertEqual(self.broken(db), self.broken(engine))
                    for pred in sorted(engine.program.idb):
                        for tup in sorted(engine.rels.get(pred, ()),
                                          key=repr)[:3]:
                            self.assertEqual(
                                db.proof(format_atom(pred, tup)),
                                proof(engine, pred, tup))
                            proved += 1
            finally:
                db.close()
        self.assertGreater(ran, 70)
        self.assertGreater(proved, 150)

    def test_the_file_keeps_rules_facts_and_answers(self):
        path = self.file()
        with Database(path, PATHS) as db:
            self.assertEqual(db.add({"edge": [("a", "b"), ("b", "c")]}), 2)
            self.assertEqual(db.add({"edge": [("a", "b")]}), 0)
            db.refresh()
        db = self.open(path=path)
        self.assertEqual(db.rules, PATHS)
        self.assertEqual(db.query("path(a, X)"), [{"X": "b"}, {"X": "c"}])
        self.assertIsNone(db.evaluation)        # nothing was evaluated

    def test_opening_and_asking_take_no_write_lock(self):
        path = self.file()
        with Database(path, PATHS) as db:
            db.add({"edge": [("a", "b")]})
            db.refresh()
        writer = self.other(path)
        writer.execute("BEGIN IMMEDIATE")
        db = Database(path, timeout=0)
        self.assertEqual(db.query("path(a, X)"), [{"X": "b"}])
        with self.assertRaisesRegex(DatalogError, "locked"):
            db.add({"edge": [("b", "c")]})
        writer.execute("ROLLBACK")
        self.assertEqual(db.add({"edge": [("b", "c")]}), 1)
        db.close()

    def test_explain_and_why_not_are_the_engines(self):
        text = "edge(a, b). edge(b, c). edge(c, d)." + PATHS
        engine, _ = evaluated(Engine, parse(text))
        db = self.open(PATHS)
        db.add({"edge": [("a", "b"), ("b", "c"), ("c", "d")]})
        for tup in (("a", "d"), ("d", "a")):
            self.assertEqual(db.explain("path(%s, %s)" % tup),
                             explain(engine, "path", tup))
        self.assertEqual(db.proof("path(d, a)"), [])
        with self.assertRaisesRegex(DatalogError, "without variables"):
            db.explain("path(a, X)")

    def test_a_long_proof(self):
        db = self.open("r(1). r(Y) :- r(X), edge(X, Y).")
        db.add({"edge": [(i, i + 1) for i in range(1, 1200)]})
        self.assertEqual(len(db.proof("r(1200)")), 2 * 1200 - 1)

    def test_retracting(self):
        db = self.open("edge(x, y)." + PATHS)
        db.add({"edge": [("a", "b"), ("b", "c")]})
        self.assertEqual(db.retract({"edge": [("b", "c")]}), 1)
        self.assertEqual(db.query("path(a, X)"), [{"X": "b"}])
        for fact, why in (("path(a, b)", "derived"),
                          ("edge(x, y)", "rules' text"),
                          ("edge(q, q)", "not in the database")):
            with self.subTest(fact), \
                    self.assertRaisesRegex(DatalogError, why):
                db.apply(fact + "~.")
        # a fact both derived and stated survives losing its derivation
        db.add({"path": [("a", "b")]})
        db.retract({"edge": [("a", "b")]})
        self.assertEqual(db.query("path(a, X)"), [{"X": "b"}])
        self.assertEqual(len(db.proof("path(a, b)")), 1)

    def test_a_script_is_applied_in_order_and_whole(self):
        db = self.open("q(X) :- p(X).")
        self.assertEqual(db.apply("p(a). p(a)~. p(b)."), 3)
        self.assertEqual(db.relation("q"), {("b",)})
        with self.assertRaisesRegex(DatalogError, "not in the database"):
            db.apply("p(c). p(b)~. p(zzz)~.")
        self.assertEqual(db.relation("q"), {("b",)})
        for bad, why in (("p(X) :- q(X).", "facts only"),
                         ("p(a) @ 2.", "weights"), ("p(a, b).", "arity"),
                         ("p(X).", "ground"), ("p(%d)." % 2**70, "64 bits")):
            with self.subTest(bad), self.assertRaisesRegex(DatalogError, why):
                db.apply(bad)
        self.assertEqual(db.relation("p"), {("b",)})

    def test_transactions(self):
        db = self.open("q(X) :- p(X). :- p(bad).")
        db.add({"p": ["a"]})
        with self.assertRaises(KeyError):
            with db.transaction():
                db.add({"p": ["bad"]})
                self.assertEqual(len(db.violations()), 1)   # seen inside
                db.set_rules("other(X) :- p(X).")
                raise KeyError
        self.assertEqual(db.relation("q"), {("a",)})
        self.assertEqual(db.violations(), [])
        # an inner failure undoes only the inner change
        with db.transaction():
            db.add({"p": ["b"]})
            with self.assertRaises(DatalogError):
                db.apply("p(c). p(zzz)~.")
        self.assertEqual(db.relation("q"), {("a",), ("b",)})

    def test_an_evaluation_that_fails_leaves_the_store_as_it_was(self):
        db = self.open("small(X) :- p(X), X < 5.")
        db.add({"p": [1, 9]})
        self.assertEqual(db.relation("small"), {(1,)})
        db.add({"p": ["a"]})
        with self.assertRaisesRegex(DatalogError, "cannot order"):
            db.query("small(X)")
        db.retract({"p": ["a"]})
        self.assertEqual(db.relation("small"), {(1,)})

    def test_changing_the_rules(self):
        path = self.file()
        db = self.open("q(X) :- p(X).", path)
        db.add({"p": ["a", "b"]})
        self.assertEqual(len(db.relation("q")), 2)
        db.set_rules("q(X, X) :- p(X). s(X) :- p(X), not t(X).")
        self.assertEqual(db.relation("q"), {("a", "a"), ("b", "b")})
        with self.assertRaisesRegex(DatalogError, "holds facts.*arity 1"):
            db.set_rules("q(X) :- p(X, _).")
        self.assertEqual(db.relation("s"), {("a",), ("b",)})
        with self.assertRaises(SafetyError):
            db.set_rules("q(X) :- p(Y).")
        # somebody else's connection notices
        with Database(path) as late:
            db.set_rules("s(X) :- p(X).")
            with self.assertRaisesRegex(DatalogError, "changed the rules"):
                late.query("s(X)")
        # a predicate the rules no longer define derives nothing
        self.assertEqual(db.relation("q"), set())

    def test_two_connections_see_each_others_facts(self):
        path = self.file()
        one, two = self.open(PATHS, path), self.open(path=path)
        one.add({"edge": [("a", "b")]})
        self.assertEqual(two.query("path(a, X)"), [{"X": "b"}])
        two.add({"edge": [("b", "c")]})
        self.assertEqual(one.query("path(a, X)"), [{"X": "b"}, {"X": "c"}])

    def test_writers_in_parallel_lose_nothing(self):
        path = self.file()
        Database(path, PATHS).close()
        errors = []

        def work(k):
            try:
                with Database(path, timeout=30) as db:
                    for i in range(5):
                        db.add({"edge": [("t%d" % k, i)]})
                        db.query("path(t%d, X)" % k)
            except Exception as exc:        # reported by the main thread
                errors.append(exc)
        threads = [threading.Thread(target=work, args=(k,)) for k in range(4)]
        for t in threads:
            t.start()
        for t in threads:
            t.join()
        self.assertEqual(errors, [])
        self.assertEqual(len(self.open(path=path).relation("path")), 20)

    def test_numbers_strings_and_no_arguments(self):
        db = self.open('wet :- rain. s(X) :- p(X, 1).')
        db.apply('rain. p(a, 1). p(b, "1"). p(c, 1.0). p(d, 1.5).')
        self.assertEqual(db.query("wet"), [{}])
        self.assertEqual(db.relation("s"), {("a",), ("c",)})
        self.assertEqual(db.query('p(X, "1")'), [{"X": "b"}])
        self.assertEqual(db.query("p(X, %d)" % 2**80), [])
        self.assertEqual(db.query("unheard_of(X)"), [])
        with self.assertRaises(SafetyError):
            db.query("p(X)")

    def test_a_table_of_the_same_name_is_not_taken_over(self):
        db = self.open()
        db.connection.execute("CREATE TABLE dl_p (mine)")
        with self.assertRaisesRegex(DatalogError, "another make"):
            db.add({"p": ["a"]})

    def test_a_file_that_is_not_a_database(self):
        path = self.file()
        with open(path, "w") as fh:
            fh.write("p(a). " * 200)
        with self.assertRaisesRegex(DatalogError, "SQLite"):
            Database(path)


class SourceTests(DatabaseCase):
    """Predicates read from tables that belong to somebody else."""

    def mapped(self, ddl, *rows, names=("x",), rules="q(X) :- p(X)."):
        db = self.open(rules)
        db.connection.execute(ddl)
        for row in rows:
            db.connection.execute("INSERT INTO t VALUES (%s)" % ", ".join(
                "?" * len(row)), row)
        db.use_table("p", "t", names)
        return db

    def test_a_typed_column_does_not_convert_what_it_meets(self):
        # in SQL itself both comparisons below would hold
        db = self.mapped("CREATE TABLE t (x TEXT COLLATE NOCASE)",
                         ("1",), ("Ann",), ("ann",),
                         rules="one(X) :- p(X), X = 1. ann(X) :- p(X), "
                               "X = ann.")
        self.assertEqual(db.connection.execute(
            "SELECT count(*) FROM t WHERE x = 1 OR x = 'ann'").fetchone(),
            (3,))
        self.assertEqual(db.relation("p"), {("1",), ("Ann",), ("ann",)})
        self.assertEqual(db.relation("one"), set())
        self.assertEqual(db.relation("ann"), {("ann",)})
        for pred in ("p", "one", "ann"):        # and as one query
            self.assertEqual(set(db.connection.execute(db.sql(pred))),
                             db.relation(pred))

    def test_null_states_nothing(self):
        db = self.mapped("CREATE TABLE t (x, y)", (1, "a"), (2, None),
                         (None, None), names=["x", "y"],
                         rules="q(X) :- p(X, _).")
        self.assertEqual(db.relation("p"), {(1, "a")})
        self.assertEqual(db.warnings(), [
            "warning: 2 rows of t left out of p/2: NULL in x or y"])
        # naming fewer columns reads more rows
        db.set_rules("")
        db.use_table("key", "T", ["X"])
        self.assertEqual(db.relation("key"), {(1,), (2,)})

    def test_values_datalog_cannot_hold_are_refused_by_name(self):
        for value in (b"\x00", float("inf"), "tab\there", "both ' and \"",
                      "zero\u200bwidth", "nul\x00inside"):
            with self.subTest(value):
                db = self.mapped("CREATE TABLE t (x)", ("ok",), (value,))
                with self.assertRaisesRegex(DatalogError,
                                            "column x of table t"):
                    db.refresh()
        db = self.mapped("CREATE TABLE t (x)", ("é",), ("it's",), (2.5,))
        self.assertEqual(db.relation("q"), {("é",), ("it's",), (2.5,)})

    def test_any_writer_makes_the_answers_stale(self):
        path = self.file()
        app = self.other(path)
        app.execute("CREATE TABLE t (id INTEGER PRIMARY KEY, x TEXT)")
        app.execute("INSERT INTO t (x) VALUES ('a')")
        db = self.open("q(X) :- p(X).", path)
        db.use_table("p", "t", ["x"])
        self.assertEqual(db.relation("q"), {("a",)})
        for change, expect in (
                ("INSERT INTO t (x) VALUES ('b')", {"a", "b"}),
                ("UPDATE t SET x = 'c' WHERE x = 'a'", {"b", "c"}),
                ("DELETE FROM t WHERE x = 'b'", {"c"}),
                ("INSERT OR REPLACE INTO t VALUES (1, 'd')", {"d"}),
                ("DELETE FROM t", set()),
                ("DROP TABLE t; CREATE TABLE t (x); "
                 "INSERT INTO t VALUES ('new')", {"new"}),
                ("INSERT INTO t VALUES ('newer')", {"new", "newer"})):
            with self.subTest(change):
                app.executescript(change)
                self.assertEqual(db.relation("q"), {(x,) for x in expect})
        before = db.evaluation
        db.query("q(X)")
        self.assertIs(db.evaluation, before)    # and only a writer does
        app.execute("DROP TABLE t")
        with self.assertRaisesRegex(DatalogError, "no such table"):
            db.query("q(X)")

    def test_a_view_is_read_again_every_time(self):
        db = self.open("q(X) :- p(X).")
        db.connection.executescript(
            "CREATE TABLE base (x, n); CREATE VIEW big AS "
            "SELECT x FROM base WHERE n > 5;")
        db.use_table("p", "big", ["x"])
        for n, expect in ((9, {("a9",)}), (3, {("a9",)}),
                          (7, {("a9",), ("a7",)})):
            db.connection.execute("INSERT INTO base VALUES (?, ?)",
                                  ("a%d" % n, n))
            self.assertEqual(db.relation("q"), expect)

    def test_a_source_is_changed_at_the_source(self):
        db = self.mapped("CREATE TABLE t (x)", ("a",))
        with self.assertRaisesRegex(DatalogError, "read from table t"):
            db.add({"p": ["b"]})
        db.forget_table("p")
        self.assertEqual(db.relation("q"), set())
        self.assertEqual(db.connection.execute(
            "SELECT count(*) FROM sqlite_master WHERE type = 'trigger'"
            ).fetchone(), (0,))
        db.add({"p": ["b"]})
        self.assertEqual(db.relation("q"), {("b",)})
        with self.assertRaisesRegex(DatalogError, "already has facts"):
            db.use_table("p", "t", ["x"])
        with self.assertRaisesRegex(DatalogError, "not read from"):
            db.forget_table("p")

    def test_mistakes_in_a_mapping(self):
        db = self.open("q(X) :- p(X).")
        db.connection.execute("CREATE TABLE t (x, y)")
        for args, why in ((("p", "nope", ["x"]), "no table 'nope'"),
                          (("p", "t", ["z"]), r"no column 'z' \(it has x, y"),
                          (("p", "t", ["x", "y"]), "arity 1, but 2 columns"),
                          (("p", "t", []), "at least one"),
                          (("P", "t", ["x"]), "cannot name"),
                          (("p", "datalog_meta", ["key"]), "no table")):
            with self.subTest(args), self.assertRaisesRegex(DatalogError,
                                                            why):
                db.use_table(*args)

    def test_a_view_needs_no_datalog(self):
        path = self.file()
        app = self.other(path)
        app.execute("CREATE TABLE link (a TEXT, b TEXT)")
        app.execute("INSERT INTO link VALUES ('x', 'y'), ('y', 'z')")
        with Database(path, PATHS) as db:
            db.use_table("edge", "link", ["a", "b"])
            app.execute("CREATE VIEW reach AS " + db.sql("path"))
        app.execute("INSERT INTO link VALUES ('z', 'x')")
        self.assertEqual(len(app.execute("SELECT * FROM reach").fetchall()),
                         9)
        db = self.open(path=path)
        with self.assertRaisesRegex(DatalogError, "nothing defines"):
            db.sql("nope")


class DatabaseCommandTests(DatabaseCase):
    """database.py, on lesson 28's program."""

    TABLES = ["--load", "programs/packages.sql",
              "--table", "depends=dependencies(package, needs)",
              "--table", "runs=services(name, package)",
              "--table", "advisory=advisories(id, package, severity)"]

    def test_lesson_28s_session(self):
        path = self.file()
        r = run_cli("database.py", "programs/packages.dl", "--db", path,
                    *self.TABLES)
        self.assertEqual(r.returncode, 3, r.stderr)     # a violation
        self.assertIn("exposed(storefront, adv_7).", r.stdout)
        self.assertIn("% uses/2 (derived) — 17 facts", r.stdout)
        self.assertIn("1 row of dependencies left out", r.stderr)
        r = run_cli("database.py", "--db", path, "-t",
                    "-u", "accepted(storefront, adv_7).", "-q", "clear(S)")
        self.assertEqual(r.returncode, 0, r.stderr)
        self.assertIn("stratum 2 (clear, open_issues): 1 gone", r.stdout)
        self.assertIn("clear(status).", r.stdout)
        r = run_cli("database.py", "--db", path, "-t",
                    "-e", "exposed(storefront, adv_7)")
        self.assertIn("the stored answers are current", r.stdout)
        self.assertIn("depends(tls, bignum)   (base fact)", r.stdout)
        view = run_cli("database.py", "--db", path, "--sql", "exposed")
        self.assertEqual(set(self.other(path).execute(view.stdout)),
                         {("storefront", "adv_7"), ("dashboard", "adv_9")})
        r = run_cli("database.py", "--db", path, "--statements")
        self.assertIn("INSERT OR IGNORE INTO dl_uses", r.stdout)

    def test_lesson_28s_exercises(self):
        # 3: a NULL as an answer
        db = self.open()
        db.connection.executescript(load("packages.sql"))
        with open(os.path.join(HERE, "exercises", "28-answers.dl")) as fh:
            db.set_rules(fh.read())
        db.use_table("depends", "dependencies", ["package", "needs"])
        db.use_table("listed", "dependencies", ["package"])
        db.use_table("runs", "services", ["name", "package"])
        self.assertEqual(db.relation("unchecked"), {("csv",)})
        self.assertEqual(db.relation("uncertain"), {("dashboard",)})
        self.assertEqual(db.relation("unlisted"), {("status",)})
        # 6: an update no rule can see is noticed, and costs a look
        before = db.evaluation
        db.connection.execute("UPDATE dependencies SET added_by = 'mei'")
        self.assertFalse(db._is_fresh())
        self.assertEqual(db.relation("unchecked"), {("csv",)})
        self.assertIs(db.evaluation, before)

    def test_mistakes(self):
        path = self.file()
        r = run_cli("database.py", "--db", path, "-q", "p(X)")
        self.assertEqual(r.returncode, 1)
        self.assertIn("no rules", r.stderr)
        self.assertFalse(os.path.exists(path))      # nothing was made
        r = run_cli("database.py", "programs/packages.dl",
                    "--table", "depends")
        self.assertEqual(r.returncode, 2)
        self.assertIn("predicate=table(column, column)", r.stderr)
