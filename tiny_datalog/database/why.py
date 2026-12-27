"""
why.py — proofs read out of the database.  (Lesson 28)

`--explain` walks from a fact to a rule that derives it, then to each
premise, always choosing premises derived strictly earlier.  Earlier is
what the stamp column says, so nothing has to be loaded: each step is
one LIMIT 1 query per rule that could have given the fact, and a proof
costs its own length, not the size of the database.

Why *not* is less tidy, and takes a copy of everything (snapshot).
"""

from __future__ import annotations

from tiny_datalog.core import Const, aggregate_of, format_fact, match, sort_key
from tiny_datalog.datalog import Engine, Step, _fold, rule_step
from tiny_datalog.database.plan import Params, Val, peers, plan, table_of


def step(db, program, stamp, pred, tup):
    """One Step of a proof, the same one datalog.py's --explain picks.
    The body solution asked for uses facts of earlier strata, or facts
    older than this one.  The fact's first derivation is such a
    solution, so the search succeeds, and as it only ever goes down a
    stratum or back in time, it cannot go round in a circle."""
    if stamp <= 0:
        return Step(pred, tup)          # stated
    for rule in program.rules:
        if rule.head.pred != pred:
            continue
        if aggregate_of(rule.head):
            values = _group(db, rule, tup)
            if values:
                return Step(pred, tup, rule, values=values)
            continue
        seed = match(rule.head.args, tup, {})
        if seed is None:
            continue
        lit = Params(stamp=stamp)
        p = plan(rule, peers(program, rule))
        p.joins += [(p.binding[v], Val(c)) for v, c in seed.items()]
        sql = p.solutions(lit, stamps={})
        for r in p.reads:
            if r.part == "all":
                continue
            sql += "\n%s +%s.stamp < :stamp" % (
                "  AND" if "\nWHERE" in sql else "WHERE", r.alias)
        if p.binding:
            sql += "\nORDER BY " + ", ".join(map(p.variable,
                                                 sorted(p.binding)))
        row = db.execute(sql + "\nLIMIT 1", lit).fetchone()
        if row:
            return rule_step(pred, tup, rule, dict(zip(p.binding, row)))
    raise AssertionError("no rule derives %s" % format_fact(pred, tup))


def _group(db, rule, tup):
    """The values an aggregate rule folded into `tup`, or None if it
    gives another value for that group, or has no such group."""
    idx, func, var = aggregate_of(rule.head)
    lit, p = Params(), plan(rule)
    for i, (a, v) in enumerate(zip(rule.head.args, tup)):
        if i == idx:
            continue
        if isinstance(a, Const):
            if a.value != v:
                return None
        else:
            p.joins.append((p.binding[a.name], Val(v)))
    values = [v for v, in db.execute("SELECT %s FROM (%s)" % (
        p.variable(var.name), p.solutions(lit)), lit)]
    if not values or _fold(func, values, rule) != tup[idx]:
        return None
    return tuple(sorted(values, key=lambda v: sort_key((v,))))


def snapshot(db, program, relations):
    """The whole database as an ordinary Engine, in memory.  Why-not
    walks every rule body to where it fails, which is easier with the
    relations at hand than one query at a time."""
    engine = Engine(program)
    for pred, arity in relations.items():
        for row in db.execute("SELECT * FROM %s" % table_of(pred)):
            engine.rels[pred].add(row[:arity])
            engine.first_seen[pred, row[:arity]] = max(row[-1], 0)
    return engine
