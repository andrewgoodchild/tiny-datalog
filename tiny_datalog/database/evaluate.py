"""
evaluate.py — semi-naive evaluation with SQLite doing the joins.  (Lesson 28)

The loop is datalog.py's, round for round.  What changes is who does the
work inside a round: each rule is one INSERT ... SELECT, and Python only
decides which statement to run next and when to stop.

One column does most of the thinking.  Every fact is stored with a
`stamp`, the round it arrived in:

    dl_path(c1, c2, stamp)

    stamp = :now - 1      the delta: what the last round added
    stamp < :now          everything known when this round began
    stamp < :now - 1      what was known before the delta
    stamp <= 0            stated, not derived

It is Engine.first_seen, kept in the table.  So the delta needs no table
of its own, and since a fact's premises always have smaller stamps than
it does, the same column later lets a proof be read back out of the
database (store.py).

Why a loop, and not one WITH RECURSIVE?  SQLite, like most engines,
lets a recursive query refer to itself once.  A rule that reads its own
relation twice, or two predicates that define each other, do not fit
(view.py goes as far as it can).  The loop takes any stratified program.
"""

from __future__ import annotations

import sqlite3
import time
import weakref
from collections import defaultdict
from contextlib import contextmanager

from tiny_datalog.core import Const, DatalogError, aggregate_of, compare
from tiny_datalog.datalog import Engine, _fold
from tiny_datalog.database.indexes import fewest_orders
from tiny_datalog.database.plan import (
    ORDERINGS, Params, check_storable, columns, literal, plan, quoted,
    row_of, storable, table_of)

# stamps of facts that are stated rather than derived
STORED, LOADED = 0, -1      # put in the store; copied in to evaluate


@contextmanager
def sql_errors():
    """SQLite's complaints, as the one error type every caller here
    already handles."""
    try:
        yield
    except (sqlite3.Error, sqlite3.Warning, OverflowError,
            UnicodeEncodeError) as exc:
        raise DatalogError("SQLite: %s" % exc) from exc


def create_relation(db, pred, arity):
    """The table for one predicate.  Its primary key is the whole fact,
    so a relation is a set by construction, and a lookup by its first
    arguments needs no further index."""
    cols = ", ".join(columns(arity))
    db.execute("CREATE TABLE IF NOT EXISTS %s (%s, stamp, PRIMARY KEY (%s)) "
               "WITHOUT ROWID" % (table_of(pred), cols, cols))


def insert_facts(db, pred, arity, rows, stamp):
    """Store facts, keeping the stamp of any already there; returns how
    many were new."""
    where = "%s/%d" % (pred, arity)
    new = 0
    sql = "INSERT OR IGNORE INTO %s VALUES (%s)" % (
        table_of(pred), ", ".join("?" * (max(arity, 1) + 1)))
    for tup in rows:
        for v in tup:
            check_storable(v, where)
        new += db.execute(sql, row_of(tup) + (stamp,)).rowcount
    return new


def insert_program_facts(db, program, stamp):
    rows = defaultdict(list)
    for fact in program.facts:
        rows[fact.head.pred].append(tuple(a.value for a in fact.head.args))
    for pred, tups in rows.items():
        insert_facts(db, pred, program.arity[pred], tups, stamp)


class Evaluator:
    """Runs a stratified program over relations already in `db` (one
    table per predicate, holding the stated facts)."""

    def __init__(self, db, program):
        self.db = db
        self.program = program
        self.now = 0                      # the current round's stamp
        self.stats = []                   # as Engine.stats
        self.rule_time = defaultdict(float)
        self._error = None                # raised inside a callback

    # -- the program as statements ------------------------------------------

    def strata(self):
        """[(level, predicates, rules)] in evaluation order."""
        by_level = defaultdict(list)
        for rule in self.program.rules:
            by_level[self.program.strata[rule.head.pred]].append(rule)
        return [(level, {r.head.pred for r in rules}, rules)
                for level, rules in sorted(by_level.items())]

    def plans(self):
        """[(level, [first-round Plan], [delta Plan])]: every rule once
        in full, then once per recursive body literal with that literal
        reading the delta."""
        out = []
        for level, preds, rules in self.strata():
            out.append((level, [plan(r, preds) for r in rules], [
                plan(r, preds, i) for r in rules
                for i, lit in enumerate(r.body)
                if not lit.negated and lit.atom.pred in preds]))
        return out

    def indexes(self):
        """The indexes the plans would use, as (pred, columns): the
        fewest that serve every set of arguments looked up by, beside
        the primary key (indexes.py); and one on the stamp of each
        relation read through its delta.

        A growing relation is always read with a condition on the stamp.
        So the stamp goes into its indexes too: without it, each entry
        found would cost a second search, of the table, to see how old
        the fact is."""
        searches, growing, deltas_of = defaultdict(set), set(), {}
        # how large a derived relation will be, nobody knows yet
        sizes = {pred: self.db.execute("SELECT count(*) FROM %s" % table_of(
            pred)).fetchone()[0] for pred in self.program.arity
            if pred not in self.program.idb}
        for _level, first, deltas in self.plans():
            for p in first + deltas:
                for pred, at in p.lookups(sizes):
                    searches[pred].add(at)
                for r in p.reads:
                    if r.part != "all":
                        growing.add(r.pred)
                    if r.part == "delta":
                        deltas_of[r.pred] = True
        return self.index_list(searches, growing) + [
            (pred, ("stamp",)) for pred in deltas_of]

    def index_list(self, searches, growing):
        return [(pred, tuple("c%d" % (i + 1) for i in order)
                 + ("stamp",) * (pred in growing))
                for pred, found in searches.items()
                for order in fewest_orders(found, self.program.arity[pred])]

    @staticmethod
    def index_sql(pred, cols):
        table = table_of(pred)
        return "CREATE INDEX IF NOT EXISTS %s ON %s (%s)" % (
            quoted("%s_%s" % (table.strip('"'), "_".join(cols)))
            if "$" in table else "%s_%s" % (table, "_".join(cols)),
            table, ", ".join(cols))

    def insert_sql(self, p, lit):
        """The statement that runs a plan for one round."""
        return "INSERT OR IGNORE INTO %s\n%s" % (
            table_of(p.rule.head.pred), self.select_sql(p, lit))

    @staticmethod
    def select_sql(p, lit, **how):
        """The facts a plan derives, stamped :now."""
        agg = aggregate_of(p.rule.head)
        head = p.rule.head
        if not agg:
            return p.select(lit, ", :now", **how)
        # group the distinct solutions by the head's other arguments
        idx, func, var = agg
        keys = [None if t is None else p.variable(head.args[i].name)
                if not isinstance(head.args[i], Const) else t.sql(lit)
                for i, t in enumerate(p.head())]
        fold = "datalog_%s(%s)" % (func, p.variable(var.name))
        group = [k for k, a in zip(keys, head.args)
                 if k is not None and not isinstance(a, Const)]
        return "SELECT %s, :now\nFROM (%s)\nGROUP BY %s" % (
            ", ".join(fold if k is None else k for k in keys),
            p.solutions(lit, **how).replace("\n", "\n      "),
            ", ".join(group) or "NULL")

    def statements(self):
        """Every statement a run executes, for people to read: constants
        in place, `:now` standing for the round."""
        out = [self.index_sql(*ix) for ix in self.indexes()]
        for _level, first, deltas in self.plans():
            out += [self.insert_sql(p, literal) for p in first + deltas]
        return out

    # -- running it ---------------------------------------------------------

    def run(self):
        with sql_errors():
            self._forget_sizes()
            for ix in self.indexes():
                self.db.execute(self.index_sql(*ix))
            for level, first, deltas in self.plans():
                self._measure(first)
                stat = {"stratum": level, "iterations": [], "preds":
                        sorted({p.rule.head.pred for p in first})}
                self.stats.append(stat)
                # round 1 runs every rule in full, the later ones only
                # the recursive rules, until a round adds nothing
                deltas = [p for p in deltas if self.has_facts(p)]
                grew = self._round(
                    [p for p in first if self.has_facts(p)], stat)
                while grew:
                    grew = self._round([p for p in deltas if any(
                        r.part == "delta" and r.pred in grew
                        for r in p.reads)], stat)
        return self

    # -- what SQLite knows when it orders a join ----------------------------

    def _measure(self, plans):
        """Have SQLite look at the finished relations these rules join:
        how many facts, and how many share a value.  Without that it
        takes every table for a large one, and the order of a join comes
        down to the order the rule was written in.  A growing relation is
        not measured: what is true of it now will not be true for long."""
        want = {r.pred for p in plans if len(p.reads) > 1
                for r in p.reads if r.part == "all"} - self._measured
        if want:
            # a sample will do: rows looked at per index
            self.db.execute("PRAGMA analysis_limit = 400")
        for pred in sorted(want):
            self.db.execute("ANALYZE main." + table_of(pred))
        self._measured |= want

    def _forget_sizes(self):
        """Drop what the last run measured.  A relation finished then may
        be a growing one now, and in any case the facts have changed."""
        self._measured = set()
        if self.db.execute("SELECT 1 FROM main.sqlite_master WHERE name = "
                           "'sqlite_stat1'").fetchone():
            self.db.executemany(
                "DELETE FROM main.sqlite_stat1 WHERE tbl = ?",
                [(table_of(p).strip('"'),) for p in self.program.arity])
            self.db.execute("ANALYZE sqlite_master")    # read it again

    def has_facts(self, p):
        """False if a relation this plan reads is empty, so that the join
        is too.  SQLite would find out, but it does not know which one,
        and may join all the others first.  In a first round a growing
        relation holds only what was stated."""
        first = all(r.part != "delta" for r in p.reads)
        return all(self.db.execute("SELECT 1 FROM %s%s LIMIT 1" % (
            table_of(r.pred), "" if r.part == "all" else
            " WHERE stamp <= 0")).fetchone()
            for r in p.reads if first or r.part == "all")

    def _round(self, plans, stat):
        """Run some plans once; the predicates that gained facts."""
        self.now += 1
        added = defaultdict(int)
        for p in plans:
            t0 = time.perf_counter()
            self.check(p)
            lit = Params(now=self.now)
            added[p.rule.head.pred] += self._execute(
                p.rule, self.insert_sql(p, lit), lit).rowcount
            self.rule_time[p.rule] += time.perf_counter() - t0
        stat["iterations"].append({p: n for p, n in added.items() if n})
        return stat["iterations"][-1]

    def params(self):
        return Params(now=self.now)

    def check(self, p, **how):
        """Raise what the evaluator would raise for a comparison that
        orders a number against a string."""
        for k, (op, _l, _r) in enumerate(p.compare):
            if op in ORDERINGS:
                lit = self.params()
                for a, b in self.db.execute(p.mixed(k, lit, **how), lit):
                    compare(op, a, b)

    def _execute(self, rule, sql, params):
        """Run one rule's statement.  The aggregates in it are
        datalog.py's own _fold, so they sum, compare and complain
        exactly as every other engine does."""
        if aggregate_of(rule.head):
            self._define(rule, "datalog_" + aggregate_of(rule.head)[1])
        return self._run(sql, params)

    def _run(self, sql, params):
        try:
            return self.db.execute(sql, params)
        except sqlite3.Error:
            error, self._error = self._error, None
            if error:
                raise error
            raise

    def _define(self, rule, name):
        """Give SQLite one rule's aggregate as a function."""
        func, outer = aggregate_of(rule.head)[1], self

        class Fold:
            def __init__(self):
                self.values = []

            def step(self, value):
                self.values.append(value)

            def finalize(self):
                try:
                    return check_storable(
                        _fold(func, self.values, rule), str(rule))
                except DatalogError as exc:
                    outer._error = exc      # SQLite drops the message
                    raise
        self.db.create_aggregate(name, 1, Fold)

    def counterexamples(self):
        """The violated constraints, in Engine._counterexamples' form."""
        out = []
        with sql_errors():
            self.now += 1
            for c in self.program.constraints:
                p = plan(c)
                self.check(p)
                lit = Params()
                found = [dict(zip(p.binding, row)) for row in
                         self.db.execute(p.solutions(lit), lit)]
                if found:
                    out.append((c, found))
        return out


class SQLEngine(Engine):
    """The base engine with its evaluation done in an in-memory SQLite
    database.  The relations and stamps are read back afterwards, so
    everything built on Engine (queries, explanations, why-not) works
    unchanged; Database, in store.py, leaves them where they are."""

    @staticmethod
    def handles(clauses):
        """False for a constant SQLite cannot store."""
        return all(storable(a.value) for c in clauses
                   for atom in [c.head] + [lit.atom for lit in c.body]
                   for a in atom.args if isinstance(a, Const))

    def run(self):
        with sql_errors():
            db = sqlite3.connect(":memory:", isolation_level=None,
                                 check_same_thread=False)
            weakref.finalize(self, db.close)    # counterexamples() needs it
            for pred, arity in self.program.arity.items():
                create_relation(db, pred, arity)
            insert_program_facts(db, self.program, STORED)
            self.evaluator = Evaluator(db, self.program).run()
            for pred, arity in self.program.arity.items():
                for row in db.execute("SELECT * FROM %s" % table_of(pred)):
                    tup = row[:arity]
                    self.rels[pred].add(tup)
                    self.first_seen[pred, tup] = row[-1]
        self._stamp = self.evaluator.now
        self.stats = self.evaluator.stats
        self.rule_time = self.evaluator.rule_time
        return self.rels

    def _counterexamples(self):
        return self.evaluator.counterexamples()
