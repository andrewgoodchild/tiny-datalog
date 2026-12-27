#!/usr/bin/env python3
"""Have an engine's answers checked by a program proved right in Lean.

    cd proofs && lake build && cd ..
    python3 proofs/check.py programs/family.dl               # every engine
    python3 proofs/check.py programs/family.dl --engine magic
    python3 proofs/check.py programs/*.dl

The checker is Checker.lean.  This side asks an engine for everything a
program derives and writes it down with a reason for each fact: a rule,
and values for its variables, that give the fact from facts listed before
it.  Finding the reasons takes a search (`order`), and checking them does
not, so the search is out here where it needs no proof.  If it is wrong,
right answers are refused; wrong ones are not accepted.

What has to be believed besides Lean is that the program and the answers
arrive as they are: `claim` below, and Main.lean, which reads them.

Aggregates are not covered yet, and neither are integrity constraints:
those are left out, since they change no answer."""

import argparse
import json
import os
import subprocess
import sys
from collections import defaultdict, deque
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, os.pardir))

from tiny_datalog.core import (                             # noqa: E402
    Atom, Const, DatalogError, Var, aggregate_of, cli, holds,
    is_comparison, match, parse, read_program, split_constraints,
    stratify, validate)
from tiny_datalog.engines import ENGINES                    # noqa: E402

BINARY = os.path.join(HERE, ".lake", "build", "bin", "check")


class Uncovered(DatalogError):
    """A program that the checker has no meaning for."""


class Checker:
    """The Lean program, kept running: one claim in, one verdict out."""

    def __init__(self):
        if not os.path.exists(BINARY):
            raise DatalogError("the checker is not built: run `lake build` "
                               "in proofs/ (proofs/README.md)")
        self.process = subprocess.Popen(
            [BINARY], stdin=subprocess.PIPE, stdout=subprocess.PIPE,
            text=True, encoding="utf-8")

    def __enter__(self):
        return self

    def __exit__(self, *_exc):
        self.process.stdin.close()
        self.process.stdout.close()
        self.process.wait()

    def check(self, clauses, answers):
        """"right", "stable" (consistent, but the program is not
        stratified, so there may be other answers), or "no: ..."."""
        self.process.stdin.write(json.dumps(claim(clauses, answers)) + "\n")
        self.process.stdin.flush()
        verdict = self.process.stdout.readline().strip()
        if not verdict or verdict.startswith("error"):
            raise DatalogError("the checker failed: %s" % (verdict or "ended"))
        return verdict


def all_answers(engine, clauses):
    """Everything an engine derives, {predicate: set of tuples}, asked one
    predicate at a time: the goal-directed ones have no other way."""
    return {pred: engine.answers(Atom(pred, tuple(
                Var("V%d" % i) for i in range(n))))
            for pred, n in validate(clauses, constraints=True).items()}


# -- writing a claim --------------------------------------------------------

def _value(v):
    if isinstance(v, str):
        return v
    exact = Fraction(v)         # every float is a fraction, exactly
    return {"n": exact.numerator, "d": exact.denominator}


def _atom(atom):
    return [atom.pred, [_value(a.value) if isinstance(a, Const) else [a.name]
                        for a in atom.args]]


def _split(rule):
    """The body as (positive atoms, negated atoms, comparisons)."""
    pos, neg, tests = [], [], []
    for lit in rule.body:
        (tests if is_comparison(lit) else neg if lit.negated
         else pos).append(lit.atom)
    return pos, neg, tests


def _fill(atom, s):
    return tuple(a.value if isinstance(a, Const) else s[a.name]
                 for a in atom.args)


def claim(clauses, answers):
    """What Main.lean reads."""
    rules, _constraints = split_constraints(clauses)
    for rule in rules:
        if aggregate_of(rule.head):
            raise Uncovered("the checker does not cover aggregates: %s" % rule)
    try:
        level = stratify(rules)
    except DatalogError:
        level = {}
    written = []
    for rule in rules:
        pos, neg, tests = _split(rule)
        written.append([
            _atom(rule.head), [_atom(a) for a in pos], [_atom(a) for a in neg],
            [[c.pred] + _atom(c)[1] for c in tests]])
    reasons = order(rules, answers)
    # a fact without a reason gets the number of no rule, to be refused
    reasons.update(((pred, tup), (len(rules), {}))
                   for pred, tups in answers.items() for tup in tups
                   if (pred, tup) not in reasons)
    return {"rules": written, "level": level, "answers": [
        [pred, [_value(v) for v in tup], k,
         {x: _value(v) for x, v in s.items()}]
        for (pred, tup), (k, s) in reasons.items()]}


def order(rules, answers):
    """{fact: (rule number, substitution)}, each fact after those its rule
    needs: forward chaining that may only find what was claimed, and looks
    up every `not` in the whole claim.  A claimed fact that is not here
    has no proof from the others."""
    reasons, queue = {}, deque()
    index = defaultdict(list)       # (pred, place, value), or (pred,): tuples
    bodies = [_split(rule) for rule in rules]
    reads = defaultdict(list)       # predicate -> [(rule number, literal)]

    def join(atoms, s):
        if not atoms:
            yield s
            return
        atom = atoms[0]
        key = next(((atom.pred, i, a.value if isinstance(a, Const)
                     else s[a.name]) for i, a in enumerate(atom.args)
                    if isinstance(a, Const) or a.name in s), (atom.pred,))
        for tup in list(index.get(key, ())):
            more = match(atom.args, tup, s)
            if more is not None:
                yield from join(atoms[1:], more)

    def conclude(k, s):
        head, (_pos, neg, tests) = rules[k].head, bodies[k]
        fact = head.pred, _fill(head, s)
        if (fact not in reasons and fact[1] in answers.get(head.pred, ())
                and all(holds(c, s) for c in tests)
                and not any(_fill(a, s) in answers.get(a.pred, ())
                            for a in neg)):
            reasons[fact] = k, s
            queue.append(fact)

    for k, (pos, _neg, _tests) in enumerate(bodies):
        for i, atom in enumerate(pos):
            reads[atom.pred].append((k, i))
        if not pos:
            conclude(k, {})
    while queue:
        pred, tup = queue.popleft()
        index[pred,].append(tup)
        for i, v in enumerate(tup):
            index[pred, i, v].append(tup)
        for k, i in reads[pred]:
            pos = bodies[k][0]
            s = match(pos[i].args, tup, {})
            if s is not None:
                for more in join(pos[:i] + pos[i + 1:], s):
                    conclude(k, more)
    return reasons


@cli
def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("files", nargs="+", metavar="FILE")
    ap.add_argument("--engine", choices=list(ENGINES),
                    help="check one engine's answers (default: every one's)")
    args = ap.parse_args(argv)
    failed = 0
    with Checker() as checker:
        for path in args.files:
            try:
                clauses = parse(read_program(path))
                for name in [args.engine] if args.engine else ENGINES:
                    if not ENGINES[name].handles(clauses):
                        continue
                    answers = all_answers(ENGINES[name](clauses), clauses)
                    verdict = checker.check(clauses, answers)
                    failed += verdict != "right"
                    print("%s: %s: %d facts: %s" % (
                        path, name, sum(map(len, answers.values())), verdict))
            except DatalogError as exc:
                print("%s: skipped: %s" % (path, str(exc).split("\n")[0]))
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
