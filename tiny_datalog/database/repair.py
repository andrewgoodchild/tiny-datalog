"""
repair.py — stored answers put right after a change.  (Lesson 30)

evaluate.py computes the answers from nothing.  This module starts from
the answers there were, and a few facts that came or went, and touches
only what depends on those.  It is lesson 10's delete-and-rederive, for
`not` and aggregates too, with one improvement that the stamps give
away for free.

The old and the new state share a table while a repair runs, and the
stamp tells them apart.  `began` is the last round there had ever been:

    stamp < -1               gone: true before, not any more
    -1 <= stamp <= began     true before, and still
    stamp > began, whole     new: not true before
    stamp > began, a half    back: it lost its proof and got another

The strata are repaired in order (lesson 3), so when one begins, the
changes below it are final.  Each goes through two phases.

1. **Withdraw.**  Look at the facts some rule derived with the help of
   what changed.  Such a fact goes if no rule still derives it from
   facts *older than itself*; then whatever it helped derive is looked
   at in turn.  "Older" is what makes this safe on a cycle, where two
   dead facts would otherwise vouch for each other for ever.

2. **Derive.**  Run the rules forward from what is new, in semi-naive
   rounds, and once backward from what is gone, since a fact may still
   follow from facts younger than itself.

DRed withdraws everything downstream of a deletion and then finds most
of it again.  Here a fact with older support left is never touched.
"""

from __future__ import annotations

from collections import defaultdict
from dataclasses import replace

from tiny_datalog.core import (
    Atom, Const, DatalogError, Literal, Rule, aggregate_of)
from tiny_datalog.datalog import violations
from tiny_datalog.database.evaluate import (
    LOADED, STORED, Evaluator, sql_errors)
from tiny_datalog.database.plan import (
    Col, Outer, Params, Read, Val, columns, peers, plan, quoted, table_of)

GONE = -2       # the stamp of a stated fact retracted, not yet repaired

# Which facts of a relation a literal reads, as a condition on the stamp.
# A join starts from "gone", "new", "dying" or "fresh", and goes on to
# "live" or "older" ones; "back" is only counted.  (The
# `+` keeps SQLite off the stamp's index where nearly every row passes.)
PARTS = {
    "gone": "{0}.stamp < -1",
    "new": "{0}.stamp > :began AND {0}.stamp < :now "
           "AND typeof({0}.stamp) = 'integer'",
    "back": "{0}.stamp > :began AND typeof({0}.stamp) = 'real'",
    "dying": "{0}.stamp = :death + 1",      # withdrawn a round ago
    "fresh": "{0}.stamp >= :now - 1 AND {0}.stamp < :now",
    "live": "+{0}.stamp >= -1 AND +{0}.stamp < :now",
    "old": "(+{0}.stamp <= :began OR typeof({0}.stamp) = 'real')",
    "older": "+{0}.stamp >= -1 AND +{0}.stamp < %s.stamp",
}
GROUPS = "#groups"      # stands for a table of groups in a plan
STARTS = ("gone", "new", "dying", "fresh", "groups")


class Refused(DatalogError):
    """A transaction undone because it broke a constraint.  `violations`
    lists them as Database.violations() does."""

    def __init__(self, broken):
        self.broken, self.violations = broken, violations(broken)
        super().__init__("refused, for breaking a constraint: %s" % "; ".join(
            str(c) for c, _found in broken))


def still_broken(db, broken):
    """Of these counterexamples, in Engine._counterexamples' form, those
    that hold now."""
    out = {}
    for c, found in broken:
        for s in found:
            p, lit = plan(c), Params()
            p.joins += [(p.binding[v], Val(x)) for v, x in s.items()]
            if db.execute(p.solutions(lit) + " LIMIT 1", lit).fetchone():
                out.setdefault(c, {})[tuple(sorted(s.items()))] = s
    return [(c, list(found.values())) for c, found in out.items()]


class Repair(Evaluator):
    """One repair.  On entry the changes to stated facts are marked by
    their stamps: GONE, or began + 1 if new.  `relations` is {predicate:
    arity}, for every predicate with a table."""

    def __init__(self, db, program, relations, began):
        super().__init__(db, program)
        self.relations, self.began = relations, began
        self.now, self.death = began + 2, GONE
        self.gone, self.new = set(), set()  # predicates with such facts
        self.matches = {}   # see _measure_all
        self.rules = defaultdict(list)      # by head, each with a number
        for k, rule in enumerate(program.rules):
            self.rules[rule.head.pred].append((k, rule))
            if aggregate_of(rule.head):
                self._define(rule, "datalog_fold_%d" % k)

    def params(self):
        return Params(now=self.now, began=self.began, death=self.death)

    # -- plans --------------------------------------------------------------

    def _ordered(self, p):
        """Settle the join order here.  SQLite would start from the
        smallest relation, not knowing how little of one has changed."""
        p.reads = [r for r, _at in p.walk({}, STARTS, self._fan)]
        p.ordered = True
        return p

    def _fan(self, read, known):
        """About how many facts a lookup by these arguments finds."""
        if len(known) == read.arity:
            return 1
        return self.matches.get((read.pred, frozenset(known)),
                                10 if known else 10 ** 6)

    def _measure_all(self):
        """Have SQLite sample each index: `matches` is how many facts share
        a value of its first column, of its first two, and so on.  It
        matters most to the test for older support, where the head binds
        something of every literal.  Is there an edge into Z from a node
        X reaches?  Ask which edges enter Z, not what X reaches."""
        self.db.execute("PRAGMA analysis_limit = 400")
        for pred in self.relations:
            table = table_of(pred)
            self.db.execute("ANALYZE main." + table)
            for index, stat in self.db.execute(
                    "SELECT idx, stat FROM main.sqlite_stat1 WHERE tbl = ?",
                    (table.strip('"'),)).fetchall():
                cols = [name for name, in self.db.execute(
                    "SELECT name FROM pragma_index_xinfo(?) WHERE key",
                    (index,))]
                numbers = [int(n) for n in stat.split() if n.isdigit()]
                for k, n in enumerate(numbers):
                    if all(c and c != "stamp" for c in cols[:k]):
                        self.matches[pred, frozenset(
                            int(c[1:]) - 1 for c in cols[:k])] = n

    def _from(self, rule, i, part, others="live"):
        """The rule's body with literal i read from one part of its
        relation, even if it stands under `not`, and the other positive
        literals from `others`."""
        body = list(rule.body)
        body[i] = Literal(body[i].atom)
        p = plan(replace(rule, body=tuple(body)))
        p.reads = [replace(r, part=part if r.at == i else others)
                   for r in p.reads]
        return self._ordered(p)

    def _toward(self, rule, args, pred, part):
        """The whole body, live, for the heads listed in a table: `args`
        are the head arguments its columns hold."""
        p = plan(rule)
        p.reads = [replace(r, part="live") for r in p.reads]
        p.reads.append(Read("g", pred, len(args), part, -1))
        p.joins += [(Col("g", n), p.term(a)) for n, a in enumerate(args)]
        return self._ordered(p)

    @staticmethod
    def _keys(rule):
        """The head's arguments, without an aggregate's."""
        agg = aggregate_of(rule.head)
        return [a for i, a in enumerate(rule.head.args)
                if not agg or i != agg[0]]

    def _starts(self, rule, gain):
        """[(literal, part)]: the changes by which a rule may gain a
        solution, or lose one.  `not q` gains by what q loses."""
        return [(i, part) for i, lit in enumerate(rule.body)
                for part, preds in (("new", self.new), ("gone", self.gone))
                if (part == "new") == (gain != lit.negated)
                and lit.atom.pred in preds]

    @staticmethod
    def _recursive(rules):
        """[(rule, i)] for the literals that read the stratum itself."""
        preds = {rule.head.pred for _k, rule in rules}
        return [(rule, i) for _k, rule in rules
                for i, lit in enumerate(rule.body)
                if not lit.negated and lit.atom.pred in preds]

    @staticmethod
    def _how(**more):
        return {"stamps": PARTS, "present": " AND +n.stamp >= -1", **more}

    def indexes(self):
        """What the joins above look up by, and every stamp."""
        searches, growing = defaultdict(set), set()
        for _level, _preds, rules in self.strata():
            growing |= {rule.body[i].atom.pred for rule, i in
                        self._recursive(list(enumerate(rules)))}
        for rule in self.program.rules + self.program.constraints:
            plans = [self._from(rule, i, "new")
                     for i, lit in enumerate(rule.body)
                     if lit.atom.pred in self.program.arity]
            if not rule.constraint:
                # from a head, any literal may be the best to go on to
                p = self._toward(rule, self._keys(rule), GROUPS, "groups")
                plans += [p] + [replace(p, reads=[
                    x for x in p.reads if x is r or x.pred == GROUPS])
                    for r in p.reads if r.pred != GROUPS]
            for p in plans:
                for r, at in p.walk({}, STARTS):
                    if r.part == "live" and at:
                        searches[r.pred].add(tuple(at))
        return self.index_list(searches, growing) + [
            (pred, ("stamp",)) for pred in self.relations]

    # -- the repair ---------------------------------------------------------

    def run(self):
        with sql_errors():
            for pred in self.relations:
                self._note(pred)
            if self.new or self.gone:
                for ix in self.indexes():
                    self.db.execute(self.index_sql(*ix))
                for pred in self.relations:
                    self.db.execute(
                        "CREATE INDEX IF NOT EXISTS %s ON %s (stamp) WHERE "
                        "stamp = 0 AND typeof(stamp) = 'real'" % (quoted(
                            table_of(pred).strip('"') + "_added"),
                            table_of(pred)))
                self._measure_all()
            for level, preds, _rules in self.strata():
                rules = [kr for p in sorted(preds) for kr in self.rules[p]]
                groups = self._groups(rules)
                self._withdraw(rules, groups)
                self._derive(rules, groups)
                for pred in preds:
                    self._note(pred)
                counts = {part: self._count(preds, PARTS[part])
                          for part in ("new", "gone", "back")}
                if any(counts.values()):
                    self.stats.append({"stratum": level,
                                       "preds": sorted(preds), **counts})
        return self

    def _rows(self, what, pred, condition):
        return self.db.execute("SELECT %s FROM %s AS r WHERE %s" % (
            what, table_of(pred), condition.format("r")), self.params())

    def _count(self, preds, condition):
        return sum(self._rows("count(*)", p, condition).fetchone()[0]
                   for p in preds)

    def _note(self, pred):
        """Record whether a predicate has changed."""
        for part, preds in (("gone", self.gone), ("new", self.new)):
            if self._rows("1", pred, PARTS[part] + " LIMIT 1").fetchone():
                preds.add(pred)

    def _groups(self, rules):
        """{rule number: table}: the groups to compute again for each
        aggregate, those with a member that came or went.  Also those of
        a stated fact retracted, which the group may still give."""
        out = {}
        for k, rule in rules:
            if not aggregate_of(rule.head):
                continue
            starts = self._starts(rule, True) + self._starts(rule, False)
            stated = rule.head.pred in self.gone
            if not starts and not stated:
                continue
            out[k] = name = "temp.datalog_groups_%d" % k
            keys = self._keys(rule)
            cols = ", ".join(columns(len(keys)))
            self.db.execute("DROP TABLE IF EXISTS " + name)
            self.db.execute("CREATE TABLE %s (%s, PRIMARY KEY (%s)) "
                            "WITHOUT ROWID" % (name, cols, cols))
            for i, part in starts:
                p, lit = self._from(rule, i, part, "any"), self.params()
                p.rule = Rule(Atom(rule.head.pred, tuple(keys)), rule.body)
                self._run("INSERT OR IGNORE INTO %s\n%s" % (name, p.select(
                    lit, **self._how(absent=False))), lit)
            if stated:
                self.db.execute("INSERT OR IGNORE INTO %s SELECT %s FROM %s "
                                "WHERE stamp < -1" % (name, ", ".join(
                                    c for c, a in zip(columns(len(
                                        rule.head.args)), rule.head.args)
                                    if a in keys) or "0",
                                    table_of(rule.head.pred)))
        return out

    # -- phase 1 ------------------------------------------------------------

    def _withdraw(self, rules, groups):
        """Mark what has lost its proof.  To find the facts to look at,
        the rest of a body is read as it was or is, without its `not`s:
        two changes may have broken one proof, and a fact looked at in
        vain does no harm."""
        self.death, died = GONE - 1, set()
        for k, rule in rules:
            pred = rule.head.pred
            if aggregate_of(rule.head):
                looks = [(self._keys(rule), "SELECT * FROM " + groups[k],
                          self.params())] if k in groups else []
            else:
                looks = [self._heads(rule, i, part)
                         for i, part in self._starts(rule, False)]
            for look in looks:
                if self._withdraw_from(pred, rule, *look):
                    died.add(pred)
        while died:
            self.death -= 1
            last, died = died, set()
            for rule, i in self._recursive(rules):
                if rule.body[i].atom.pred in last and self._withdraw_from(
                        rule.head.pred, rule, *self._heads(rule, i, "dying")):
                    died.add(rule.head.pred)

    def _heads(self, rule, i, part):
        lit = self.params()
        return rule.head.args, self._from(rule, i, part, "any").select(
            lit, **self._how(absent=False)), lit

    def _withdraw_from(self, pred, rule, args, heads, lit):
        """Of the derived facts whose `args` are among `heads`, withdraw
        those no rule derives from older facts; how many."""
        cols = [c for c, a in zip(columns(len(rule.head.args)),
                                  rule.head.args or [None])
                if not args or any(a is b for b in args)]
        where = "(%s) IN (%s)" % (", ".join(cols), heads) if args \
            or not rule.head.args else "EXISTS (%s)" % heads
        return self._run(
            "UPDATE %s SET stamp = :death\nWHERE +stamp > 0 AND +stamp <= "
            ":began\n  AND %s%s" % (table_of(pred), where, "".join(
                "\n  AND " + self._unsupported(k, r, lit)
                for k, r in self.rules[pred])), lit).rowcount

    def _unsupported(self, k, rule, lit):
        """The condition that a rule does not derive the row at hand from
        facts older than it.  Age matters only within a stratum: facts
        of a finished one cannot rest on this fact, whatever their
        stamps.  (So it never matters to an aggregate.)"""
        table, agg = table_of(rule.head.pred), aggregate_of(rule.head)
        p = plan(rule, peers(self.program, rule))
        p.reads = [replace(r, part="live" if r.part == "all" else "older")
                   for r in p.reads]
        cols = [Outer(table, c) for c in columns(len(rule.head.args))]
        for i, a in enumerate(rule.head.args):
            if agg and i == agg[0]:
                continue
            p.joins.append((cols[i], p.term(a)) if isinstance(a, Const)
                           else (p.term(a), cols[i]))
        how = self._how(stamps={**PARTS, "older": PARTS["older"] % table})
        self._ordered(p)
        if agg:
            return "%s IS NOT (SELECT datalog_fold_%d(%s) FROM (%s))" % (
                cols[agg[0]].sql(lit), k, p.variable(agg[2].name),
                p.solutions(lit, **how))
        return "NOT EXISTS (SELECT 1%s)" % p.source(
            lit, compared="{1} {0} {2}".format, **how)

    # -- phase 2 ------------------------------------------------------------

    def _derive(self, rules, groups):
        """Add what now follows, and bring back what still does."""
        grew = set()

        def add(rule, p, **how):
            if self._add(rule, p, **how):
                grew.add(rule.head.pred)
        for k, rule in rules:
            if k in groups:
                add(rule, self._toward(rule, self._keys(rule), GROUPS,
                                       "groups"),
                    table=lambda pred, name=groups[k]:
                    name if pred == GROUPS else table_of(pred))
            if aggregate_of(rule.head):
                continue
            for i, part in self._starts(rule, True):
                add(rule, self._from(rule, i, part))
            if self._rows("1", rule.head.pred,
                          PARTS["gone"] + " LIMIT 1").fetchone():
                add(rule, self._toward(rule, rule.head.args, rule.head.pred,
                                       "gone"))
        while grew:
            self.now += 1
            last, grew = grew, set()
            for rule, i in self._recursive(rules):
                if rule.body[i].atom.pred in last:
                    add(rule, self._from(rule, i, "fresh"))

    def _add(self, rule, p, **how):
        """Run one plan; how many facts it added or brought back."""
        self.check(p, **self._how(**how))
        lit = self.params()
        head = rule.head
        return self._execute(
            rule, "INSERT INTO %s\n%s\nON CONFLICT (%s) DO UPDATE\n"
            "  SET stamp = :now + 0.5 WHERE stamp < -1" % (
                table_of(head.pred), self.select_sql(p, lit, **self._how(
                    **how)), ", ".join(columns(len(head.args)))),
            lit).rowcount

    # -- afterwards ---------------------------------------------------------

    def broken(self, gain=True):
        """The constraints this change violates, in Engine._counterexamples'
        form, with the counterexamples there were not before.  Each needs
        a fact that came, or one gone under a `not`, so it is enough to
        start from those.  With gain=False, the counterexamples there were
        before and are not now: the same, read in the old state."""
        others, how = "live", self._how()
        if not gain:
            others = "old"
            how["present"] = " AND " + PARTS["old"].format("n")
        out = []
        with sql_errors():
            for c in self.program.constraints:
                found = {}
                for i, part in self._starts(c, gain):
                    p, lit = self._from(c, i, part, others), self.params()
                    self.check(p, **how)
                    for row in self._run(p.solutions(lit, **how), lit):
                        s = dict(zip(p.binding, row))
                        found[tuple(sorted(s.items()))] = s
                if found:
                    out.append((c, list(found.values())))
        return out

    def finish(self, sources):
        """Forget the old state.  `sources` are the predicates whose
        stated facts are copies.  Returns the last round used."""
        for pred in self.gone:
            self.db.execute("DELETE FROM %s WHERE stamp < -1"
                            % table_of(pred))
        for pred in self.new:
            self.db.execute("UPDATE %s SET stamp = ? WHERE stamp = ?"
                            % table_of(pred), (
                                LOADED if pred in sources else STORED,
                                self.began + 1))
        return self.now
