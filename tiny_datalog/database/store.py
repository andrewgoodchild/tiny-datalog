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

Only the first kind is state.  refresh() deletes the others and
evaluates again, whenever a question arrives and something has changed:
add(), apply() and new rules mark the answers stale, and a table of
yours does so by a trigger (sources.py).  That is simple, right, and
costs in proportion to all the data; repairing only what a change
touches is lesson 10's subject.
"""

from __future__ import annotations

import sqlite3
from contextlib import contextmanager

from tiny_datalog.core import (
    Atom, Const, DatalogError, Literal, Rule, Var, _PREDICATE,
    check_query_atom, format_fact, lint, match, parse, parse_goal,
    python_facts, sort_key, validate)
from tiny_datalog.datalog import (
    Program, render_proof, violations, walk_proof, whynot)
from tiny_datalog.database.evaluate import (
    LOADED, STORED, Evaluator, create_relation, insert_facts,
    insert_program_facts, sql_errors)
from tiny_datalog.database.plan import (
    Params, check_storable, columns, plan, quoted, row_of, storable,
    table_of)
from tiny_datalog.database.sources import Sources, source_sql
from tiny_datalog.database.view import single_query
from tiny_datalog.database.why import snapshot, step

SCHEMA = """
CREATE TABLE IF NOT EXISTS datalog_meta (key TEXT PRIMARY KEY, value);
CREATE TABLE IF NOT EXISTS datalog_relations (
    pred TEXT PRIMARY KEY, arity INTEGER);
CREATE TABLE IF NOT EXISTS datalog_sources (
    pred TEXT PRIMARY KEY, source TEXT, columns TEXT);
INSERT OR IGNORE INTO datalog_meta VALUES
    ('rules', ''), ('stale', 1), ('schema', 0);
"""


class Database:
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
        try:
            with sql_errors():
                known = {n for n, in self._exec(
                    "SELECT name FROM sqlite_master WHERE type = 'table'")}
            if "datalog_meta" not in known:
                with self.transaction():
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
        them.  One inside another can fail, and be undone, by itself."""
        with self._begin("IMMEDIATE"):
            yield self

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
        if not fresh:
            with self.transaction():
                if not self._is_fresh():    # nobody else did it meanwhile
                    self._refresh()
                yield

    # -- small reads and writes of our own tables ---------------------------

    def _meta(self, key):
        with sql_errors():
            return self._exec("SELECT value FROM datalog_meta "
                              "WHERE key = ?", (key,)).fetchone()[0]

    def _set_meta(self, key, value):
        self._exec("UPDATE datalog_meta SET value = ? WHERE key = ?",
                   (value, key))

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
        with self.transaction():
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
            self._set_meta("stale", 1)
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
                self._set_meta("stale", 1)
        return changed

    def _store(self, pred, tup):
        # a fact that is already derived becomes a stated one as well
        known = self._stamp(pred, tup)
        if known is None:
            return insert_facts(self.connection, pred, len(tup), [tup], STORED)
        if known == STORED:
            return 0
        self._exec("UPDATE %s SET stamp = 0 WHERE %s" % (
            table_of(pred), self._is_row(tup)), row_of(tup))
        return 1

    def _retract(self, pred, tup):
        stamp = self._stamp(pred, tup)
        if stamp != STORED:
            raise DatalogError("cannot retract %s: %s" % (
                format_fact(pred, tup)[:-1],
                "it is not in the database" if stamp is None else
                "the rules' text states it" if stamp == LOADED else
                "it is derived, so retract what it rests on"))
        self._exec("DELETE FROM %s WHERE %s" % (
            table_of(pred), self._is_row(tup)), row_of(tup))
        return 1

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
        names = list(names)
        if not _PREDICATE.match(pred) or pred == "not":
            raise DatalogError("%r cannot name a predicate" % (pred,))
        if not names:
            raise DatalogError("%s needs at least one column of %s"
                               % (pred, table))
        with self.transaction():
            table, names = self._sources.find(table, names)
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
            self._set_meta("stale", 1)

    def forget_table(self, pred):
        """Undo use_table: the predicate is no longer read from there."""
        with self.transaction():
            if pred not in self._sources.all():
                raise DatalogError("%s is not read from a table" % pred)
            self._sources.remove(pred)
            self._set_meta("stale", 1)

    # -- evaluation ---------------------------------------------------------

    def _is_fresh(self):
        """Are the derived facts those of the current facts and rules?
        The schema version catches what triggers miss: a source dropped,
        or made again without them."""
        if self._meta("rules") != self._text:
            raise DatalogError("another connection changed the rules: open "
                               "the database again")
        return (not self._meta("stale")
                and self._meta("schema") == self._schema_version()
                and self._sources.all_watched())

    def _schema_version(self):
        return self._exec("PRAGMA schema_version").fetchone()[0]

    def refresh(self):
        """Evaluate again if anything has changed, as any question does."""
        with self._current():
            pass

    def _refresh(self):
        for pred, arity in self._arity().items():
            self._relation(pred, arity)
            self._exec("DELETE FROM %s WHERE stamp <> 0" % table_of(pred))
        insert_program_facts(self.connection, self.program, LOADED)
        self._sources.copy(LOADED)
        self.evaluation = Evaluator(self.connection, self.program).run()
        self._set_meta("stale", 0)
        self._set_meta("schema", self._schema_version())

    # -- questions ----------------------------------------------------------

    def _atom(self, goal):
        atom = parse_goal(goal) if isinstance(goal, str) else goal
        check_query_atom(atom, self._arity())
        return atom

    def answers(self, goal):
        """The set of facts (tuples) matching a goal."""
        with self._current():
            return self._answers(self._atom(goal))

    def relation(self, pred):
        """Every fact of a predicate, as a set of tuples."""
        with self._current():
            return self._answers(Atom(pred, tuple(
                Var("X%d" % i) for i in range(self._arity().get(pred, 0)))))

    def _answers(self, atom):
        if atom.pred not in self._relations() or not all(
                storable(a.value) for a in atom.args
                if isinstance(a, Const)):
            return set()
        lit = Params()
        p = plan(Rule(Atom("answer", atom.args), (Literal(atom),)))
        n = len(atom.args)
        return {row[:n] for row in self._exec(p.select(lit), lit)}

    def query(self, goal):
        """The answers to a goal, one dict per answer, sorted:

            db.query("exposed(S, C)")  -> [{"S": "app", "C": ...}, ...]"""
        with self._current():
            atom = self._atom(goal)
            names = list(dict.fromkeys(
                a.name for a in atom.args
                if isinstance(a, Var) and not a.anonymous))
            rows = {tuple(s[n] for n in names) for s in (
                match(atom.args, tup, {}) for tup in self._answers(atom))}
        return [dict(zip(names, row)) for row in sorted(rows, key=sort_key)]

    def violations(self):
        """The integrity constraints that fail, with counterexamples, as
        Engine.violations gives them."""
        return violations(self._counterexamples())

    def _counterexamples(self):
        with self._current():
            return Evaluator(self.connection, self.program).counterexamples()

    def warnings(self):
        """What is legal but probably not meant: lint's warnings, and
        rows of your tables left out for a NULL."""
        with self._current():
            clauses = parse(self.rules)
            # a predicate with facts in the database is defined there
            clauses += [Rule(Atom(p, (Const(0),) * n), ()) for p, n in
                        self._relations().items() if p in self._sources.all()
                        or self._exec("SELECT 1 FROM %s LIMIT 1"
                                      % table_of(p)).fetchone()]
            out = lint(clauses)
            for pred, table, names, n in self._sources.left_out():
                out.append(
                    "warning: %d row%s of %s left out of %s/%d: NULL in %s"
                    % (n, "" if n == 1 else "s", table, pred, len(names),
                       " or ".join(names)))
            return out

    # -- why ----------------------------------------------------------------

    def proof(self, goal):
        """Why a fact holds, as datalog.proof gives it: a list of Steps,
        empty if it does not hold."""
        with self._current():
            return self._proof(*self._fact(goal))

    def explain(self, goal):
        """Why a fact holds, or why not, as lines of text."""
        with self._current():
            pred, tup = self._fact(goal)
            steps = self._proof(pred, tup)
            if steps:
                return render_proof(steps,
                                    "absent from its completed stratum")
            return whynot(snapshot(self.connection, self.program,
                                   self._relations()), pred, tup)

    def _fact(self, goal):
        atom = self._atom(goal)
        if not all(isinstance(a, Const) for a in atom.args):
            raise DatalogError("explain takes one fact, without variables: "
                               "%s" % atom)
        return atom.pred, tuple(a.value for a in atom.args)

    def _proof(self, pred, tup):
        if self._stamp(pred, tup) is None:
            return []
        return walk_proof((pred, tup), lambda f: step(
            self.connection, self.program, self._stamp(*f), *f))

    # -- the SQL itself -----------------------------------------------------

    def statements(self):
        """The statements a refresh runs for the rules, to read."""
        return Evaluator(self.connection, self.program).statements()

    def sql(self, pred):
        """One query, for this file, that gives every fact of a predicate
        from the tables as they are when it runs: no refresh, and no
        Datalog, needed.  Keep it with CREATE VIEW.  Refused for rules
        that read their own recursion twice (see view.py)."""
        with self.transaction():
            arity, sources = self._arity(), self._sources.all()
            if pred not in arity:
                raise DatalogError("nothing defines %s" % pred)
            for p in arity:         # a query needs its tables to exist
                self._relation(p, arity[p])

        def stored(p):
            return [source_sql(*sources[p]) if p in sources else
                    "SELECT %s FROM main.%s WHERE stamp = 0" % (
                        ", ".join(columns(arity[p])), table_of(p))]
        return single_query(self.program, pred, arity, stored)
