"""
plan.py — a rule body as a query plan, and the plan as SQL.  (Lesson 28)

A Datalog rule says what to join.  SQL says it with table aliases,
column names and a WHERE clause.  This module goes from one to the other
in two steps, with a small data structure in between:

    rule  --plan()-->  Plan  --Plan.select()-->  SQL text

The Plan is the *logical* half: which relations are read, which columns
must be equal, what is compared, what must be absent.  It mentions no
SQL.  Three users render the same Plan three ways: evaluate.py runs it
in a loop, view.py folds it into one recursive query, and store.py asks
it for one proof step.  (Midlog, FlowLog's IR and Raqlet's DLIR are the
same idea at full size.)

How values are kept.  Every Datalog relation is a table whose columns
have *no declared type*, because a declared type makes SQLite convert:
in a TEXT column the number 1 is stored as '1', and comparing the two
finds them equal.  Datalog says 1 and "1" are different constants.
Undeclared columns store what they are given and compare it as it is.
"""

from __future__ import annotations

import math
import re
import sqlite3
from dataclasses import dataclass, field

from tiny_datalog.core import (
    Const, DatalogError, aggregate_of, body_order, is_comparison)

ORDERINGS = ("<", "<=", ">", ">=")


# ---------------------------------------------------------------------------
# Names and values
# ---------------------------------------------------------------------------

def quoted(name):
    """Any text as an SQL identifier."""
    return '"%s"' % name.replace('"', '""')


def table_of(pred):
    """The table holding a predicate.  SQL names ignore case and Datalog's
    do not, so a capital is marked: fooBar -> dl_foo$bar.  (`$` cannot
    appear in a predicate, so no two predicates share a table.)"""
    name = "dl_" + re.sub("[A-Z]", lambda m: "$" + m.group().lower(), pred)
    return quoted(name) if "$" in name else name


def columns(arity):
    """The columns of a relation.  A table needs at least one, so a
    predicate with no arguments gets c0, which always holds 0."""
    return ["c%d" % i for i in range(1, arity + 1)] or ["c0"]


def row_of(tup):
    """A fact's arguments as a row for columns()."""
    return tuple(tup) or (0,)


def storable(value):
    """Can SQLite hold this constant exactly?  Its integers have 64 bits
    where Python's have no limit, and its text is UTF-8."""
    if isinstance(value, str):
        try:
            value.encode()
        except UnicodeEncodeError:
            return False
        return True
    return isinstance(value, float) or -2**63 <= value < 2**63


def check_storable(value, where):
    if not storable(value):
        raise DatalogError(
            "%s: SQLite cannot store %r exactly (integers have 64 bits, "
            "and text must be valid Unicode)" % (where, value))
    return value


def literal(value):
    """A constant as SQL text, for SQL that must stand on its own."""
    check_storable(value, "constant")
    if isinstance(value, str):
        return "'%s'" % value.replace("'", "''")
    if isinstance(value, float):
        # older SQLites read some decimals a last digit out
        db = sqlite3.connect(":memory:")
        try:
            if db.execute("SELECT %r" % value).fetchone()[0] != value:
                raise DatalogError("this SQLite does not read %r back "
                                   "exactly" % value)
        finally:
            db.close()
    return repr(value)


class Params(dict):
    """Collects constants as named parameters: calling it with a value
    returns the placeholder to put in the SQL.  Values never become part
    of SQL text this way, which is both safe and exact."""

    def __call__(self, value):
        name = "v%d" % (len(self) + 1)
        self[name] = check_storable(value, "constant")
        return ":" + name


# ---------------------------------------------------------------------------
# The plan
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class Col:
    """Argument `pos` (from 0) of the body literal read as `alias`."""
    alias: str
    pos: int

    def sql(self, _lit):
        return "%s.c%d" % (self.alias, self.pos + 1)


@dataclass(frozen=True)
class Val:
    """A constant."""
    value: object

    def sql(self, lit):
        return lit(self.value)


@dataclass(frozen=True)
class Outer:
    """A column of the row an enclosing statement is looking at."""
    table: str
    column: str

    def sql(self, _lit):
        return "%s.%s" % (self.table, self.column)


@dataclass(frozen=True)
class Read:
    """One positive body literal.  `part` says which facts of `pred` it
    may see: "all" of a finished relation; or, while the relation is
    still growing, those from "before" this round, only the "delta" the
    last round added, or the "old" ones from before that.  `at` is the
    literal's place in the body."""
    alias: str
    pred: str
    arity: int
    part: str = "all"
    at: int = 0


@dataclass
class Plan:
    """A rule body, ready to be written as a query."""
    rule: object
    reads: list = field(default_factory=list)      # [Read]
    joins: list = field(default_factory=list)      # [(Col, Col or Val)]
    compare: list = field(default_factory=list)    # [(op, term, term)]
    absent: list = field(default_factory=list)     # [(pred, [term])]
    binding: dict = field(default_factory=dict)    # variable -> Col
    ordered: bool = False       # join in the order of `reads`, no other

    def term(self, arg):
        """A rule argument as a Col or a Val."""
        return Val(arg.value) if isinstance(arg, Const) \
            else self.binding[arg.name]

    def head(self):
        """The head's arguments as terms; an aggregate's place is None."""
        agg = aggregate_of(self.rule.head)
        return [None if agg and i == agg[0] else self.term(a)
                for i, a in enumerate(self.rule.head.args)]

    # -- rendering ----------------------------------------------------------

    # the `+` stops SQLite using the stamp index for a condition that
    # nearly every row meets
    STAMPS = {"delta": "{0}.stamp = :now - 1", "before": "+{0}.stamp < :now",
              "old": "+{0}.stamp < :now - 1"}

    def source(self, lit, table=table_of, compared=None, absent=True,
               stamps=STAMPS, present=""):
        """The FROM and WHERE of the query.  `lit` writes a constant and
        `table` names a predicate's relation.  `compared` renders one
        comparison; None leaves them out, with the negations.  `present`
        is a further condition on a row n for it to count as a fact."""
        where = ["%s = %s" % (a.sql(lit), b.sql(lit)) for a, b in self.joins]
        where += [stamps[r.part].format(r.alias) for r in self.reads
                  if r.part in stamps]
        if compared:
            where += [compared(op, a.sql(lit), b.sql(lit))
                      for op, a, b in self.compare]
        if absent:
            where += [
                "NOT EXISTS (SELECT 1 FROM %s AS n WHERE %s%s)" % (
                    table(pred), " AND ".join(
                        "n.%s = %s" % (c, t.sql(lit)) for c, t in
                        zip(columns(len(terms)), terms or [Val(0)])),
                    present)
                for pred, terms in self.absent]
        text = ""
        if self.reads:
            # to SQLite, CROSS JOIN means a join it may not reorder
            text += "\nFROM " + (
                " CROSS JOIN " if self.ordered else ", ").join(
                "%s AS %s" % (table(r.pred), r.alias) for r in self.reads)
        if where:
            text += "\nWHERE " + "\n  AND ".join(where)
        return text

    def select(self, lit, extra="", **how):
        """SELECT the head (`extra` is appended to its columns)."""
        how.setdefault("compared", "{1} {0} {2}".format)
        cols = [t.sql(lit) for t in self.head()] or ["0"]
        return "SELECT " + ", ".join(cols) + extra + self.source(lit, **how)

    def solutions(self, lit, **how):
        """SELECT every distinct body solution, one column per variable:
        v1, v2, ... in the order of `self.binding`.  Relations are sets
        and every column is bound to a variable or fixed, so a body
        cannot produce the same solution twice."""
        how.setdefault("compared", "{1} {0} {2}".format)
        cols = ["%s AS v%d" % (c.sql(lit), i) for i, c in
                enumerate(self.binding.values(), 1)] or ["0 AS v0"]
        return "SELECT " + ", ".join(cols) + self.source(lit, **how)

    def variable(self, name):
        """The column of solutions() that holds a variable."""
        return "v%d" % (list(self.binding).index(name) + 1)

    def mixed(self, k, lit, **how):
        """The k-th comparison asked as a question whose every answer is
        a mistake: the pairs that would set a number against a string.
        SQLite would answer `5 < 'a'` (every number sorts before every
        string); Datalog refuses.  Like the evaluator, it looks only at
        solutions the earlier comparisons let through."""
        op, left, right = self.compare[k]
        a, b = left.sql(lit), right.sql(lit)
        early = Plan(self.rule, self.reads, self.joins, self.compare[:k])
        test = "(typeof(%s) = 'text') <> (typeof(%s) = 'text')" % (a, b)
        early.ordered = self.ordered
        source = early.source(lit, **{
            **how, "compared": "{1} {0} {2}".format, "absent": False})
        return "SELECT %s, %s%s%s %s LIMIT 1" % (
            a, b, source, "\n  AND" if "\nWHERE" in source else "\nWHERE",
            test)

    # -- physical advice ----------------------------------------------------

    def lookups(self, sizes):
        """The (pred, argument positions) this plan would look up by, if
        it starts from the delta (or, without one, from the read with
        the most constants, or the smallest) and always goes next to the
        read with the most arguments known, or the smallest of those.
        `sizes` counts the facts of the relations whose size is known.
        SQLite chooses its own order; this only decides which indexes it
        finds waiting."""
        return [(r.pred, tuple(at)) for r, at in self.walk(sizes)
                if r.part != "delta" and at]

    def walk(self, sizes, first=("delta",), fan=None):
        """The reads in that order, each with the argument positions known
        when it is reached.  `first` names the parts to start from.  If
        `fan(read, positions)` can say how many facts to expect there,
        the fewest go first instead."""
        pinned = {a for a, b in self.joins if isinstance(b, (Val, Outer))}
        same = {}                       # Col -> the Cols equal to it
        for a, b in self.joins:
            if isinstance(b, Col):
                same.setdefault(a, set()).add(b)
                same.setdefault(b, set()).add(a)
        # columns joined to one variable are all equal to its first one
        for group in list(same.values()):
            for c in list(group):
                same[c] |= group - {c}
        done, out, left = set(), [], list(self.reads)

        def known(r):
            return [i for i in range(r.arity) if Col(r.alias, i) in pinned
                    or same.get(Col(r.alias, i), set()) & done]
        while left:
            r = max(left, key=lambda r: (
                r.part in first, -fan(r, known(r)) if fan else 0,
                len(known(r)), -sizes.get(r.pred, math.inf)))
            left.remove(r)
            out.append((r, known(r)))
            done |= {Col(r.alias, i) for i in range(r.arity)}
        return out


def peers(program, rule):
    """The predicates computed in the same stratum as a rule's head, the
    ones whose facts may rest on each other."""
    level = program.strata[rule.head.pred]
    return {r.head.pred for r in program.rules
            if program.strata[r.head.pred] == level}


def plan(rule, growing=(), delta=None):
    """The Plan for a rule body.  `growing` holds the predicates still
    being computed, and `delta` is the index of the body literal to read
    from the last round's facts only (the semi-naive restriction).

    A rule with two recursive literals gets a plan for each, and two new
    facts that join would be found by both.  So a recursive literal to
    the left of the delta reads only what is older than the delta, and
    every solution is found exactly once."""
    p = Plan(rule)
    for i in body_order(rule.body):     # positives first: they bind
        lit = rule.body[i]
        args = lit.atom.args
        if is_comparison(lit):
            p.compare.append((lit.atom.pred, p.term(args[0]),
                              p.term(args[1])))
        elif lit.negated:
            p.absent.append((lit.atom.pred, [p.term(a) for a in args]))
        else:
            alias = "t%d" % (len(p.reads) + 1)
            part = ("all" if lit.atom.pred not in growing
                    else "before" if delta is None or i > delta
                    else "delta" if i == delta else "old")
            p.reads.append(Read(alias, lit.atom.pred, len(args), part, i))
            for pos, a in enumerate(args):
                here = Col(alias, pos)
                if isinstance(a, Const) or a.name in p.binding:
                    p.joins.append((here, p.term(a)))
                else:
                    p.binding[a.name] = here
    return p
