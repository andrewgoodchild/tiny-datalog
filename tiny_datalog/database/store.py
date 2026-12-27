"""
store.py — Database: rules kept beside the data.  (Lesson 28)

    db = Database("shop.db", rules)
    db.use_table("depends", "dependencies", ["package", "needs"])
    db.add({"vulnerable": [("core", "cve_2026_0001")]})
    db.query("exposed(S, C)")
    db.explain("exposed(app, cve_2026_0001)")

The file is an ordinary SQLite database.  It may be one that another
application already owns: everything here is kept in tables of its own.

    dl_<predicate>      one per predicate: its facts, and the stamp of
                        each (evaluate.py)
    datalog_meta        the rules' text, and whether answers are current
    datalog_relations   which predicates have a table, and their arity
    datalog_sources     which predicates are read from a table of yours

A fact comes from one of three places, and its stamp says which:

    stamp  0    put in the store by add() or apply()
    stamp -1    stated in the rules' text, or copied from your table
    stamp > 0   derived

Only the first kind is state; the others can be had again from it.  When
a question arrives and something has changed, the answers are brought up
to date.  New rules mean evaluating from nothing (evaluate.py).  New
facts mean a repair of what they touch (repair.py), and so that it can
start from them, two stamps say what has changed since the answers were
last right:

    stamp 0.0   put in the store since then.  Equal to 0 in every query,
                so it is a stored fact to anyone who reads the table
    stamp -2    retracted since then

A table of yours marks the answers stale by a trigger, and is then
compared with the copy (sources.py).

enforce() turns the constraints from a report into a condition: a
transaction that breaks one is undone.  (Lesson 30)
"""

from __future__ import annotations

import sqlite3
from contextlib import contextmanager

from tiny_datalog.core import (
    Const, DatalogError, Rule, format_fact, parse, python_facts, validate)
from tiny_datalog.datalog import Program
from tiny_datalog.database.evaluate import (
    LOADED, STORED, Evaluator, create_relation, insert_facts,
    insert_program_facts, sql_errors)
from tiny_datalog.database.plan import (
    check_storable, columns, quoted, row_of, storable, table_of)
from tiny_datalog.database.questions import Questions
from tiny_datalog.database.repair import (
    GONE, Refused, Repair, still_broken)
from tiny_datalog.database.sources import Sources

# A stored fact the answers do not reflect yet.  0.0 = 0 in SQL as here,
# so only typeof tells it from the others; the partial index that
# Repair.indexes makes finds it without looking at them.
ADDED = 0.0
IS_ADDED = "stamp = 0 AND typeof(stamp) = 'real'"

SCHEMA = """
CREATE TABLE IF NOT EXISTS datalog_meta (key TEXT PRIMARY KEY, value);
CREATE TABLE IF NOT EXISTS datalog_relations (
    pred TEXT PRIMARY KEY, arity INTEGER);
CREATE TABLE IF NOT EXISTS datalog_sources (
    pred TEXT PRIMARY KEY, source TEXT, columns TEXT);
INSERT OR IGNORE INTO datalog_meta VALUES ('rules', ''), ('stale', 0);
"""


class Database(Questions):
    """Facts and rules in a SQLite file, and the questions to ask them.

    `rules` is a program's text.  It is saved in the file, replacing the
    rules already there, so a later Database(path) needs only the path.
    Without a path everything is in memory.  `connection` is the sqlite3
    connection, for SQL of your own."""

    def __init__(self, path=":memory:", rules=None, timeout=5.0):
        with sql_errors():
            # autocommit: transactions begin and end where we say
            self.connection = sqlite3.connect(
                path, timeout=timeout, isolation_level=None)
        self._exec = self.connection.execute
        self._sources = Sources(self.connection)
        self._depth = 0
        self.program = self._text = None    # the rules, parsed; their text
        self.evaluation = None      # the last refresh's Evaluator
        self._first = {}    # what this transaction did to counterexamples
        try:
            with sql_errors():
                known = {n for n, in self._exec(
                    "SELECT name FROM sqlite_master WHERE type = 'table'")}
            if "datalog_meta" not in known:
                with self._begin("IMMEDIATE"):
                    for statement in SCHEMA.split(";")[:-1]:
                        self._exec(statement)
            self.set_rules(self.rules if rules is None else rules)
        except BaseException:
            self.connection.close()
            raise

    def close(self):
        self.connection.close()

    def __enter__(self):
        return self

    def __exit__(self, *_exc):
        self.close()

    # -- transactions -------------------------------------------------------

    @contextmanager
    def transaction(self):
        """All of the changes made inside, or none of them:

            with db.transaction():
                db.add(...)
                db.apply(...)

        Questions asked inside see the changes.  Any exception undoes
        them.  One inside another can fail, and be undone, by itself.

        If the constraints are enforced, the outermost one ends by
        checking them, and raises Refused if the changes made inside
        break any.  What was broken before does not count: another
        program may have done that, through a table of its own."""
        with self._checked():
            yield self

    @contextmanager
    def _checked(self, new_rules=False):
        outermost = not self._depth
        with self._begin("IMMEDIATE"):
            if outermost:
                if self.enforced and not new_rules and not self._is_fresh():
                    self._refresh()     # so that the rest is our doing
                self._first = {}
            yield
            if outermost and self.enforced:
                if not self._is_fresh():
                    self._refresh()
                broken = still_broken(self.connection, [
                    (c, [s]) for (c, _), (s, came) in self._first.items()
                    if came])
                if broken:
                    raise Refused(broken)

    @contextmanager
    def _begin(self, kind):
        begin, commit, undo = "BEGIN " + kind, "COMMIT", ["ROLLBACK"]
        if self._depth:
            name = "datalog_%d" % self._depth
            begin, commit = "SAVEPOINT " + name, "RELEASE " + name
            undo = ["ROLLBACK TO " + name, commit]
        before = self.program, self._text
        with sql_errors():
            self._exec(begin)
            self._depth += 1
            try:
                yield
                self._exec(commit)
            except BaseException:
                if self.connection.in_transaction:
                    for statement in undo:
                        self._exec(statement)
                self.program, self._text = before   # set_rules changes them
                raise
            finally:
                self._depth -= 1

    @contextmanager
    def _current(self):
        """A consistent view of up-to-date answers.  Reading alone does
        not lock other readers out; only a refresh needs to write."""
        with self._begin("DEFERRED"):
            fresh = self._is_fresh()
            if fresh:
                yield
        if not fresh:       # not transaction(): asking breaks no rule
            with self._begin("IMMEDIATE"):
                if not self._is_fresh():    # nobody else did it meanwhile
                    self._refresh()
                yield

    # -- small reads and writes of our own tables ---------------------------

    def _meta(self, key):
        with sql_errors():
            row = self._exec("SELECT value FROM datalog_meta "
                             "WHERE key = ?", (key,)).fetchone()
        return row and row[0]

    def _set_meta(self, key, value):
        self._exec("INSERT OR REPLACE INTO datalog_meta VALUES (?, ?)",
                   (key, value))

    def _relations(self):
        """{predicate: arity} for every predicate with a table."""
        return dict(self._exec("SELECT * FROM datalog_relations ORDER BY "
                               "pred"))

    def _relation(self, pred, arity):
        """Make sure a predicate has its table."""
        if pred in self._relations():
            return
        name = table_of(pred).strip('"')
        if self._exec("SELECT 1 FROM sqlite_master WHERE name = ? COLLATE "
                      "NOCASE", (name,)).fetchone():
            raise DatalogError("%s needs a table %s, but the database has "
                               "one of another make" % (pred, name))
        create_relation(self.connection, pred, arity)
        self._exec("INSERT INTO datalog_relations VALUES (?, ?)",
                   (pred, arity))

    # -- rules --------------------------------------------------------------

    @property
    def rules(self):
        """The rules' text."""
        return self._meta("rules")

    def set_rules(self, text):
        """Replace the rules.  Stored facts stay."""
        clauses = parse(text)
        program = Program(clauses)
        for c in clauses:
            for atom in [c.head] + [lit.atom for lit in c.body]:
                for a in atom.args:
                    if isinstance(a, Const):
                        check_storable(a.value, str(c))
        if text == self.rules:          # opening a file only reads it
            self.program, self._text = program, text
            return
        with self._checked(new_rules=True):
            for pred, arity in self._relations().items():
                if program.arity.get(pred, arity) == arity:
                    continue
                if pred in self._sources.all() or self._has_stored(pred):
                    raise DatalogError(
                        "the rules use %s with arity %d, but the database "
                        "holds facts for it with arity %d"
                        % (pred, program.arity[pred], arity))
                self._exec("DROP TABLE %s" % table_of(pred))
                self._exec("DELETE FROM datalog_relations WHERE pred = ?",
                           (pred,))
            self._set_meta("rules", text)
            self._set_meta("round", None)
            # the next refresh makes the indexes these rules want
            for pred in self._relations():
                for name, in self._exec(
                        "SELECT name FROM sqlite_master WHERE type = 'index' "
                        "AND tbl_name = ? AND sql IS NOT NULL",
                        (table_of(pred).strip('"'),)).fetchall():
                    self._exec("DROP INDEX " + quoted(name))
            self.program, self._text = program, text

    def _arity(self):
        """Every predicate's arity: the rules' and the stored ones'."""
        return {**self._relations(), **self.program.arity}

    # -- facts --------------------------------------------------------------

    def add(self, facts):
        """Store facts, given as {predicate: rows}; returns how many were
        new.  Rows are what run_program's `facts` takes."""
        return self._change(python_facts(facts))

    def retract(self, facts):
        """Remove stored facts, given as {predicate: rows}."""
        return self._change([Rule(c.head, (), retract=True)
                             for c in python_facts(facts)])

    def apply(self, script):
        """Apply a script of changes, `fact.` to add and `fact~.` to
        retract, in the order written and all or nothing.  Returns how
        many changed anything."""
        return self._change(parse(script))

    def _change(self, clauses):
        for c in clauses:
            if c.body:
                raise DatalogError("expected facts only, got a rule: %s" % c)
            if c.weight is not None:
                raise DatalogError("a database stores no weights: %s" % c)
        changed = 0
        with self.transaction():
            sources = self._sources.all()
            arity = validate(clauses, self._arity())
            for c in clauses:
                pred, tup = c.head.pred, tuple(a.value for a in c.head.args)
                if pred in sources:
                    raise DatalogError(
                        "%s is read from table %s: change it there"
                        % (pred, sources[pred][0]))
                self._relation(pred, arity[pred])
                changed += (self._retract if c.retract
                            else self._store)(pred, tup)
            if changed:
                self._set_meta("changed", 1)
        return changed

    def _store(self, pred, tup):
        known = self._stamp(pred, tup)
        if known is None:
            return insert_facts(self.connection, pred, len(tup), [tup], ADDED)
        if known == STORED:
            return 0
        # it was true already: derived, or loaded, or taken out just now
        self._restamp(pred, tup, STORED)
        return 1

    def _retract(self, pred, tup):
        stamp = self._stamp(pred, tup)
        if stamp != STORED:
            stamp = None if stamp == GONE else stamp
            raise DatalogError("cannot retract %s: %s" % (
                format_fact(pred, tup)[:-1],
                "it is not in the database" if stamp is None else
                "the rules' text states it" if stamp == LOADED else
                "it is derived, so retract what it rests on"))
        if isinstance(stamp, float):        # no answer knows of it yet
            self._exec("DELETE FROM %s WHERE %s" % (
                table_of(pred), self._is_row(tup)), row_of(tup))
        else:
            self._restamp(pred, tup, LOADED if any(
                c.head.pred == pred and row_of(tup) == row_of(
                    tuple(a.value for a in c.head.args))
                for c in self.program.facts) else GONE)
        return 1

    def _restamp(self, pred, tup, stamp):
        self._exec("UPDATE %s SET stamp = ? WHERE %s" % (
            table_of(pred), self._is_row(tup)), (stamp,) + row_of(tup))

    @staticmethod
    def _is_row(tup):
        return " AND ".join("%s = ?" % c for c in columns(len(tup)))

    def _has_stored(self, pred):
        return bool(self._exec("SELECT 1 FROM %s WHERE stamp = 0 LIMIT 1"
                               % table_of(pred)).fetchone())

    def _stamp(self, pred, tup):
        """A fact's stamp, or None if it is not there."""
        if not all(map(storable, tup)) \
                or self._relations().get(pred) != len(tup):
            return None
        row = self._exec("SELECT stamp FROM %s WHERE %s" % (
            table_of(pred), self._is_row(tup)), row_of(tup)).fetchone()
        return row and row[0]

    # -- facts from tables of yours -----------------------------------------

    def use_table(self, pred, table, names):
        """Read a predicate's facts from columns of an existing table (or
        view), one fact per distinct row without a NULL (sources.py)."""
        with self.transaction():
            table, names = self._sources.find(pred, table, list(names))
            arity = self._arity().get(pred, len(names))
            if arity != len(names):
                raise DatalogError(
                    "%s has arity %d, but %d column%s named" % (
                        pred, arity, len(names),
                        " is" if len(names) == 1 else "s are"))
            self._relation(pred, arity)
            if self._has_stored(pred):
                raise DatalogError("%s already has facts stored under it"
                                   % pred)
            self._sources.set(pred, table, names)
            self._set_meta("round", None)

    def forget_table(self, pred):
        """Undo use_table: the predicate is no longer read from there."""
        with self.transaction():
            if pred not in self._sources.all():
                raise DatalogError("%s is not read from a table" % pred)
            self._sources.remove(pred)
            self._set_meta("round", None)

    # -- evaluation ---------------------------------------------------------

    def _is_fresh(self):
        """Are the derived facts those of the current facts and rules?
        The schema version catches what triggers miss: a source dropped,
        or made again without them."""
        if self._meta("rules") != self._text:
            raise DatalogError("another connection changed the rules: open "
                               "the database again")
        return (self._meta("round") is not None
                and not self._meta("changed") and not self._meta("stale")
                and self._meta("schema") == self._schema_version()
                and self._sources.all_watched())

    def _schema_version(self):
        return self._exec("PRAGMA schema_version").fetchone()[0]

    def refresh(self):
        """Bring the answers up to date, as any question does."""
        with self._current():
            pass

    def _refresh(self):
        began = self._meta("round")
        if began is None:
            self._evaluate()
            if self._meta("enforce"):   # nothing to compare with
                self._first = {}
                self._saw(Evaluator(
                    self.connection, self.program).counterexamples(), True)
            return
        relations = self._relations()
        for pred in relations:
            self._exec("UPDATE %s SET stamp = ? WHERE %s" % (
                table_of(pred), IS_ADDED), (began + 1,))
        sources = self._sources.all()
        if self._meta("stale") or not self._sources.all_watched() \
                or self._meta("schema") != self._schema_version():
            self._sources.compare(began + 1, GONE, self.program.facts)
        repair = Repair(self.connection, self.program, relations, began)
        repair.run()
        if repair.new or repair.gone:
            self.evaluation = repair
            self._set_meta("repaired", 1)
        if self._meta("enforce"):
            self._saw(repair.broken(), True)
            self._saw(repair.broken(gain=False), False)
        self._done(repair.finish(sources))

    def _saw(self, broken, came):
        """Note counterexamples that came, or went.  Only the first time
        counts: one that went was there when the transaction began, and is
        not its doing even if it comes again.  (That holds for a change
        undone since, too: it says what there was before it.)"""
        for c, found in broken:
            for s in found:
                self._first.setdefault((c, tuple(sorted(s.items()))),
                                       (s, came))

    def _evaluate(self):
        """Everything again, from the stated facts."""
        for pred, arity in self._arity().items():
            self._relation(pred, arity)
            self._exec("DELETE FROM %s WHERE stamp <> 0" % table_of(pred))
            self._exec("UPDATE %s SET stamp = 0 WHERE %s" % (
                table_of(pred), IS_ADDED))
        insert_program_facts(self.connection, self.program, LOADED)
        self._sources.copy(LOADED)
        self.evaluation = Evaluator(self.connection, self.program).run()
        self._set_meta("repaired", 0)
        self._done(self.evaluation.now)

    def _done(self, last):
        self._set_meta("round", last)
        self._set_meta("changed", 0)
        self._set_meta("stale", 0)
        self._set_meta("schema", self._schema_version())

    # -- constraints --------------------------------------------------------

    @property
    def enforced(self):
        """Is a change that breaks a constraint refused?"""
        return bool(self._meta("enforce"))

    def enforce(self, on=True):
        """From now on refuse, with Refused, a transaction that breaks a
        constraint.  The file remembers, so it holds for every program
        that changes facts or rules through a Database.  Refused itself
        if a constraint is broken already."""
        self.refresh()      # worth keeping, even if we go on to refuse
        with self.transaction():
            if on and not self.enforced:
                broken = self._counterexamples()
                if broken:
                    raise Refused(broken)
            self._set_meta("enforce", int(on))
