"""
view.py — a whole predicate as one SQL query.  (Lesson 28)

evaluate.py runs a program as many statements, driven from Python.  This
module writes the rules behind one predicate as a single WITH RECURSIVE
query instead, which any program that speaks SQL can run, or keep:

    CREATE VIEW exposed AS WITH RECURSIVE ...

Such a view needs no Datalog and is never out of date.  The price is
expressiveness.  SQLite lets a recursive query read itself once, so:

* a rule with one recursive literal (*linear*) translates directly,
  since SQL's working table is exactly the semi-naive delta;
* predicates that define each other are *fused* into one table with a
  tag column saying whose row it is, because SQLite has no mutual
  recursion between queries;
* a rule that reads its own recursion twice is refused.

The loop raises an error where Datalog has no answer, such as ordering
a number against a string.  A view cannot raise one of its own, so it
provokes SQLite's: "integer overflow".  It may do so for a pair of
values the loop would never have compared, since SQLite tests rows as
soon as it can.  Too strict is the safe side to be wrong on.
"""

from __future__ import annotations

from collections import defaultdict

from tiny_datalog.core import (
    Const, DatalogError, _tarjan, aggregate_of, is_comparison)
from tiny_datalog.database.plan import (
    ORDERINGS, columns, literal, plan, quoted, row_of)

# abs() of the smallest integer has no 64-bit answer: a portable raise
FAIL = "abs(-9223372036854775808)"


def _is_text(sql):
    return "(typeof(%s) = 'text')" % sql


def compared(op, a, b):
    """One comparison, failing loudly on a number against a string."""
    if op not in ORDERINGS:
        return "%s %s %s" % (a, op, b)
    return "CASE WHEN %s = %s THEN %s %s %s ELSE %s END" % (
        _is_text(a), _is_text(b), a, op, b, FAIL)


def folded(func, v):
    """One aggregate over a group, failing loudly where _fold would."""
    if func == "count":
        return "count(*)"
    if func == "sum":
        return "sum(CASE WHEN %s THEN %s ELSE %s END)" % (
            _is_text(v), FAIL, v)
    return "CASE WHEN min(%s) = max(%s) THEN %s(%s) ELSE %s END" % (
        _is_text(v), _is_text(v), func, v, FAIL)


def single_query(program, pred, arity=None, stored=lambda pred: []):
    """The SQL text of a query giving every fact of `pred`.
    `stored(pred)` lists SELECTs for facts kept outside the program, and
    `arity` covers the predicates that have only those."""
    arity = arity or program.arity
    facts = defaultdict(list)
    for f in program.facts:
        facts[f.head.pred].append(tuple(a.value for a in f.head.args))
    rules = defaultdict(list)
    for r in program.rules:
        rules[r.head.pred].append(r)

    def reads(p):
        return [lit.atom.pred for r in rules[p] for lit in r.body
                if not is_comparison(lit)]

    # the predicates `pred` rests on, each after what it reads
    order, seen, stack = [], {pred}, [(pred, iter(reads(pred)))]
    while stack:
        p, rest = stack[-1]
        for q in rest:
            if q not in seen:
                seen.add(q)
                stack.append((q, iter(reads(q))))
                break
        else:
            order.append(p)
            stack.pop()
    scc = _tarjan(seen, {(p, q, False) for p in seen for q in reads(p)})
    groups = defaultdict(list)
    for p in order:
        groups[scc[p]].append(p)

    ctes = []
    for p in order:
        group = groups[scc[p]]
        if p == group[-1]:          # everything the group reads is done
            ctes += _group(group, arity, facts, rules, stored)
    return "WITH RECURSIVE\n%s\nSELECT * FROM %s" % (
        ",\n".join(ctes), quoted(pred))


def _cte(name, cols, branches):
    # UNION, not UNION ALL: a relation is a set, and this is what ends
    # the recursion.  A lone branch has no UNION to remove duplicates.
    text = "\nUNION\n".join(branches)
    if len(branches) == 1:
        text = text.replace("SELECT ", "SELECT DISTINCT ", 1)
    return "%s(%s) AS (\n  %s\n)" % (quoted(name), ", ".join(cols),
                                     text.replace("\n", "\n  "))


def _group(group, arity, facts, rules, stored):
    """The WITH entries for one set of mutually recursive predicates."""
    fused = len(group) > 1
    name = "|".join(group)          # no predicate name contains a |
    width = max(max(arity[p], 1) for p in group)
    base, step = [], []
    for tag, p in enumerate(group):
        def branch(select, width=width, tag=tag, p=p):
            """A SELECT of p's columns as one of the fused table's."""
            if not fused:
                return select
            cols = columns(arity[p])
            return "SELECT %s FROM (%s)" % (", ".join(
                [str(tag)] + cols + ["NULL"] * (width - len(cols))), select)

        cols = columns(arity[p])
        base += [branch(s) for s in stored(p)]
        if facts[p]:
            base.append(branch("SELECT %s FROM (VALUES %s)" % (
                ", ".join("column%d AS %s" % (i, c)
                          for i, c in enumerate(cols, 1)),
                ", ".join("(%s)" % ", ".join(map(literal, row_of(t)))
                          for t in facts[p]))))
        for r in rules[p]:
            own = [lit for lit in r.body if not lit.negated
                   and lit.atom.pred in group]
            if len(own) > 1:
                raise DatalogError(
                    "%s cannot be one SQL query: this rule reads its own "
                    "recursion %d times, and SQLite allows one.  Rewrite it "
                    "with one recursive literal, or let the evaluator run "
                    "it: %s" % (p, len(own), r))
            (step if own else base).append(
                _rule(r, tag, width, group, name) if own or fused
                else _rule(r))
    if not base:        # no facts and no way to start: empty
        base = ["SELECT %s WHERE 0" % ", ".join(
            ["NULL"] * (width + fused if fused else max(arity[group[0]], 1)))]
    if not fused:
        return [_cte(name, columns(arity[group[0]]), base + step)]
    cols = columns(width)
    return [_cte(name, ["tag"] + cols, base + step)] + [
        _cte(p, columns(arity[p]), ["SELECT %s FROM %s WHERE tag = %d" % (
            ", ".join(cols[:max(arity[p], 1)]), quoted(name), tag)])
        for tag, p in enumerate(group)]


def _rule(rule, tag=None, width=0, group=(), name=""):
    """One rule as one SELECT, over the WITH entries before it.  In a
    fused group (`tag` given and more than one member) it reads and
    writes the tagged table."""
    fused = len(group) > 1
    p = plan(rule)
    agg = aggregate_of(rule.head)

    def table(pred):
        return quoted(name if fused and pred in group else pred)

    how = {"table": table, "compared": compared}
    if agg:
        idx, func, var = agg
        cols = [folded(func, p.variable(var.name)) if t is None
                else t.sql(literal) if isinstance(a, Const)
                else p.variable(a.name)
                for t, a in zip(p.head(), rule.head.args)]
        keys = [p.variable(a.name) for i, a in enumerate(rule.head.args)
                if i != idx and not isinstance(a, Const)]
        text = "SELECT %s\nFROM (%s)\nGROUP BY %s" % (
            ", ".join(cols), p.solutions(literal, **how).replace(
                "\n", "\n      "), ", ".join(keys) or "NULL")
        return text     # never fused: aggregates cannot recurse
    cols = [t.sql(literal) for t in p.head()] or ["0"]
    source = p.source(literal, **how)
    if fused:
        cols = [str(tag)] + cols + ["NULL"] * (width - len(cols))
        tags = ["%s.tag = %d" % (r.alias, group.index(r.pred))
                for r in p.reads if r.pred in group]
        if tags:
            source += ("\n  AND " if "\nWHERE" in source else "\nWHERE ") \
                + " AND ".join(tags)
    return "SELECT " + ", ".join(cols) + source
