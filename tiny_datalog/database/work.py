"""
work.py — how much each rule's join did, step by step.  (Lesson 29)

A join is slow because of what it goes through, which neither the size
of the inputs nor that of the answer shows.  This module counts it:
for every rule, in the order SQLite joins its body, the rows there are
after one literal, after two, and so on.  (Other systems call this
EXPLAIN ANALYZE.)

Nothing is recorded while the rules run.  The stamps are the record.
Round n read the facts stamped n - 1 as its delta and those stamped
less than n as everything known, and both can still be told apart when
the run is over.  So the joins of all the rounds together are one query
over the finished relations: the same join, with a table of the round
numbers beside it and `rounds.now` where the statement had `:now`.

The counts are exact, and cost about what the evaluation did.
"""

from __future__ import annotations

import re
from dataclasses import dataclass, replace

from tiny_datalog.core import Atom, Const, Rule
from tiny_datalog.database.evaluate import sql_errors
from tiny_datalog.database.plan import Params, plan, table_of


@dataclass(frozen=True)
class Step:
    """One literal of a join: how SQLite reads it ("all of it", "by X",
    "the new facts"), and the rows the join has after it."""
    literal: object
    access: str
    rows: int


@dataclass(frozen=True)
class Work:
    """What one rule did: in its first round, or (`delta`, the recursive
    literal that read the new facts) over all the later ones."""
    rule: object
    delta: object
    steps: tuple
    found: int          # solutions, after comparisons and negation

    @property
    def rows(self):
        return sum(s.rows for s in self.steps)


def _join_order(evaluator, p):
    """[(Read, access)] in the order SQLite reads them, from its own
    account of the query."""
    lit = Params(now=evaluator.now)
    reads, out = {r.alias: r for r in p.reads}, []
    for row in evaluator.db.execute(
            "EXPLAIN QUERY PLAN " + evaluator.insert_sql(p, lit), lit):
        m = re.match(r"(?:SCAN|SEARCH) (?:TABLE \S+ AS )?(t\d+)\b(.*)",
                     row[-1])
        if m and m.group(1) in reads:
            r = reads.pop(m.group(1))
            args = p.rule.body[r.at].atom.args
            by = [str(args[int(c) - 1]) if c != "0" else "itself"
                  for c in re.findall(r"\bc(\d+)=\?", m.group(2))]
            if "stamp=?" in m.group(2):
                by = ["the new facts"] + ["by " + b for b in by]
            elif by:
                by = ["by " + ", ".join(by)]
            out.append((r, ", ".join(by) or "all of it"))
    return out + [(r, "") for r in reads.values()]


def _count(evaluator, p, chosen, tests):
    """Rows of the join of the `chosen` reads of a plan, over the whole
    run; with `tests`, only those that pass the comparisons and
    negations too."""
    body = p.rule.body
    lits = [body[r.at] for r in chosen]
    if tests:
        taken = {r.at for r in p.reads}
        lits += [lit for i, lit in enumerate(body) if i not in taken]
    q = plan(Rule(Atom("count", ()), tuple(lits)))
    q.reads = [replace(new, part=r.part) for new, r in zip(q.reads, chosen)]
    grown = [r.pred for r in p.reads if r.part == "delta"]
    if grown:   # it ran in the round after each that added to its delta
        rounds = ("(SELECT DISTINCT stamp + 1 AS now FROM %s WHERE stamp > 0)"
                  " AS rounds" % table_of(grown[0]))
        stamps = {part: test.replace(":now", "rounds.now")
                  for part, test in p.STAMPS.items()}
    else:       # the first round: growing relations held stated facts only
        rounds, stamps = "(SELECT 1)", {"before": "+{0}.stamp <= 0"}
    lit = Params()
    text = q.source(lit, stamps=stamps, absent=tests,
                    compared="{1} {0} {2}".format if tests else None)
    text = text.replace("\nFROM ", "\nFROM %s, " % rounds, 1) \
        if q.reads else "\nFROM " + rounds + text
    return evaluator.db.execute("SELECT count(*)" + text, lit).fetchone()[0]


def work(evaluator):
    """[Work] for every rule of an evaluated program that had facts to
    join, most rows first."""
    out = []
    with sql_errors():
        for _level, first, deltas in evaluator.plans():
            for p in filter(evaluator.has_facts, first + deltas):
                order = _join_order(evaluator, p)
                steps = tuple(
                    Step(p.rule.body[r.at], access, _count(
                        evaluator, p, [r for r, _ in order[:n]], False))
                    for n, (r, access) in enumerate(order, 1))
                delta = [p.rule.body[r.at] for r in p.reads
                         if r.part == "delta"]
                found = steps[-1].rows if steps else 0
                if p.compare or p.absent or not steps:
                    found = _count(evaluator, p, [r for r, _ in order], True)
                out.append(Work(p.rule, delta[0] if delta else None,
                                steps, found))
    return sorted(out, key=lambda w: -w.rows)      # stable: rule order


def report(works, facts):
    """Works as lines of text.  `facts` counts a predicate's facts."""
    lines = []
    for w in works:
        lines.append("%s%s" % (w.rule, "   (later rounds)" if w.delta
                               else ""))
        rows = ["{:,}".format(s.rows) for s in w.steps]
        text = [str(s.literal) for s in w.steps]
        for n, t, s in zip(rows, text, w.steps):
            lines.append("  %12s rows  %-*s  %s" % (
                n, max(map(len, text)), t, s.access))
        lines.append("  %12s found, for the %s facts of %s" % (
            "{:,}".format(w.found), "{:,}".format(facts(w.rule.head.pred)),
            w.rule.head.pred))
        lines.append("")
    return [line.rstrip() for line in lines]
