#!/usr/bin/env python3
"""
subsumption.py — KL-ONE-style concept subsumption, compiled to Datalog.
(Lesson 12, which ends with a tour of this module.)

KL-ONE (Brachman, late 1970s) organised knowledge as *concepts* with
structured definitions, and its party trick was the classifier: state
what a Father is, and the system *discovers* where Father belongs in the
concept hierarchy.  The reasoning service underneath is **subsumption**:
C is subsumed by D (written C ⊑ D) iff every possible instance of C must
be an instance of D — a statement about definitions, not about any
particular database.

This module implements subsumption for the EL concept language —
conjunction and existential restriction — with disjointness, role
hierarchies and role chains, by the standard completion-rule calculus.
That is the core of what the SNOMED-scale reasoners (ELK, Snorocket)
do; "Where this stops", below, has the rest.  The twist that earns it a
place in this repository: after normalisation, the completion rules are
*literally a positive Datalog program*, and this module simply compiles
the ontology to facts + seven rules, or nine if it relates its roles to
each other, and hands them to the engine from datalog.py.
Classification is a fixpoint; goal-directed subsumption checks even work
under magic sets.  (`--emit` prints the compiled Datalog so you can run
it yourself.)

Ontology syntax (parsed with the repository's own parser — concept
expressions are the compound terms Datalog itself forbids):

    isa(man, person).                       % primitive: necessary only
    define(parent, and(person, some(has_child, person))).
                                            % defined: necessary AND
                                            % sufficient — classifiable
    role(has_child).                        % optional declaration
    disjoint(cat, dog).                     % cat ⊓ dog ⊑ ⊥
    subrole(caused_by, linked_to).          % caused_by ⊑ linked_to
    chain(site, part_of, site).             % site ∘ part_of ⊑ site: the
                                            % site of a thing is also the
                                            % site it is part of

Expressions: atomic names, and(...) with two or more conjuncts, and
some(role, expression).  The predicates subs, link, concept, isa1, isa2,
isa_some, some_isa, the concept name bot (⊥) and concept names beginning
gen_ are reserved.

Normalisation introduces fresh names (gen_1, gen_2, ...) for nested
complex expressions — one inclusion per fresh name, direction chosen by
which side of ⊑ the expression sits on.  This is a conservative
extension: subsumptions among the *named* concepts are unchanged.

Where this stops
----------------
EL⁺ with ⊥: EL plus role inclusions (`subrole/2`, `chain/3`) and
disjointness (`disjoint/2` = A ⊓ B ⊑ ⊥), enough to detect unsatisfiable
definitions.  A transitive role is chain(r, r, r).  No ⊤, reflexive
roles, nominals, datatypes, or ABox: definitions only, never
individuals.  The completion-rule *method* extends to all of that —
that is exactly how EL++ reasoners are built — but these nine rules are
complete only for what is listed above.
"""

from __future__ import annotations

import argparse
import sys
import time

from collections import defaultdict

from tiny_datalog.core import (
    Atom, cli, Const, DatalogError, Literal, parse, read_program,
    refuse_retractions, Rule, Struct, Var)
from tiny_datalog.datalog import Engine, Program

_RESERVED = {"subs", "link", "concept", "isa1", "isa2", "isa_some",
             "some_isa", "bot"}

class Ontology:
    """An EL TBox, normalised on load into the four axiom forms:

        isa1(A, B)         A ⊑ B
        isa2(A1, A2, B)    A1 ⊓ A2 ⊑ B
        isa_some(A, r, B)  A ⊑ ∃r.B
        some_isa(r, A, B)  ∃r.A ⊑ B

    and two forms for roles, which need no normalising:

        subrole(r, s)      r ⊑ s
        chain(r, s, t)     r ∘ s ⊑ t
    """

    def __init__(self):
        self.isa1, self.isa2 = [], []
        self.isa_some, self.some_isa = [], []
        self.disjoint = []      # (A, B) pairs: A ⊓ B ⊑ ⊥
        self.subrole, self.chain = [], []
        self.concepts = set()   # every atomic name, fresh ones included
        self.named = set()      # concepts the user actually named
        self.roles = set()
        self.told = set()       # (sub, super) pairs stated syntactically
        self._memo = {}         # normalised expression -> fresh name
        self._fresh = 0
        self._supers = None     # classification cache

    # -- loading ------------------------------------------------------------

    @classmethod
    def from_text(cls, text):
        ont = cls()
        clauses = parse(text)
        refuse_retractions(clauses)
        for clause in clauses:
            if clause.body:
                raise DatalogError(
                    "an ontology contains only facts, not rules: %s" % clause)
            pred, args = clause.head.pred, clause.head.args
            if pred == "isa" and len(args) == 2:
                ont._axiom(args[0], args[1], told=True)
            elif pred == "define" and len(args) == 2:
                if not isinstance(args[0], Const):
                    raise DatalogError(
                        "define/2 needs an atomic concept name: %s" % clause)
                # A definition is an equivalence: both inclusions.
                ont._axiom(args[0], args[1], told=True)
                ont._axiom(args[1], args[0])
            elif pred == "role" and len(args) == 1:
                ont.roles.add(ont._role_name(args[0]))
            elif pred == "primitive" and len(args) == 1:
                ont._concept_name(args[0])
            elif pred == "disjoint" and len(args) == 2:
                ont.disjoint.append((ont._concept_name(args[0]),
                                     ont._concept_name(args[1])))
            elif (pred, len(args)) in (("subrole", 2), ("chain", 3)):
                getattr(ont, pred).append(tuple(map(ont._role_name, args)))
            else:
                raise DatalogError(
                    "unknown ontology statement %s/%d (expected isa/2, "
                    "define/2, role/1, primitive/1, disjoint/2, subrole/2 "
                    "or chain/3): %s"
                    % (pred, len(args), clause))
        return ont

    # -- names --------------------------------------------------------------

    def _concept_name(self, term):
        if not isinstance(term, Const) or not isinstance(term.value, str):
            raise DatalogError("expected an atomic concept name, got %s" % (term,))
        if term.value in _RESERVED or term.value.startswith("gen_"):
            raise DatalogError("%r is reserved by the compilation%s" % (term.value,
                "" if term.value in _RESERVED else  # gen_N would merge with a fresh name
                " (gen_ names are the fresh concepts of normalisation)"))
        self.concepts.add(term.value)
        self.named.add(term.value)
        return term.value

    def _role_name(self, term):
        if not isinstance(term, Const) or not isinstance(term.value, str):
            raise DatalogError("expected an atomic role name, got %s" % (term,))
        self.roles.add(term.value)
        return term.value

    def _gen(self):
        self._fresh += 1
        name = "gen_%d" % self._fresh
        self.concepts.add(name)   # fresh names are concepts, but not named
        return name

    # -- normalisation ------------------------------------------------------
    #
    # The direction of each fresh-name inclusion follows the expression's
    # side of ⊑.  On the right (A ⊑ ...expr...) the fresh name goes BELOW
    # the expression; on the left (...expr... ⊑ B) it goes ABOVE.  Either
    # way the extension is conservative — a model may always interpret the
    # fresh name as exactly the expression.

    @staticmethod
    def _conjuncts(expr):
        # flatten nested and(...)s into one list
        if isinstance(expr, Struct) and expr.functor == "and":
            return [c for a in expr.args for c in Ontology._conjuncts(a)]
        return [expr]

    def _axiom(self, lhs, rhs, told=False):
        """Assert lhs ⊑ rhs for arbitrary expressions."""
        if isinstance(lhs, Const):
            self._sub_atom_expr(self._concept_name(lhs), rhs, told=told)
        elif isinstance(rhs, Const):
            self._sub_expr_atom(lhs, self._concept_name(rhs))
        else:
            mid = self._gen()          # Ĉ ⊑ D̂  →  Ĉ ⊑ A, A ⊑ D̂
            self._sub_expr_atom(lhs, mid)
            self._sub_atom_expr(mid, rhs)

    def _sub_atom_expr(self, a, expr, told=False):
        """a ⊑ expr, a atomic."""
        if isinstance(expr, Const):
            b = self._concept_name(expr)
            self.isa1.append((a, b))
            if told:
                self.told.add((a, b))
        elif isinstance(expr, Struct) and expr.functor == "and":
            for c in self._conjuncts(expr):
                self._sub_atom_expr(a, c, told=told)
        elif isinstance(expr, Struct) and expr.functor == "some" \
                and len(expr.args) == 2:
            r = self._role_name(expr.args[0])
            self.isa_some.append((a, r, self._below(expr.args[1])))
        else:
            raise DatalogError("not an EL concept expression: %s" % (expr,))

    def _sub_expr_atom(self, expr, b):
        """expr ⊑ b, b atomic, expr compound (callers send an atomic
        expr to _sub_atom_expr instead)."""
        if isinstance(expr, Struct) and expr.functor == "and":
            atoms = [self._above(c) for c in self._conjuncts(expr)]
            # binarise a1 ⊓ a2 ⊓ a3 ⊑ b through fresh intermediates
            while len(atoms) > 2:
                t = self._gen()
                self.isa2.append((atoms[0], atoms[1], t))
                atoms = [t] + atoms[2:]
            if len(atoms) == 1:
                self.isa1.append((atoms[0], b))
            else:
                self.isa2.append((atoms[0], atoms[1], b))
        elif isinstance(expr, Struct) and expr.functor == "some" \
                and len(expr.args) == 2:
            r = self._role_name(expr.args[0])
            self.some_isa.append((r, self._above(expr.args[1]), b))
        else:
            raise DatalogError("not an EL concept expression: %s" % (expr,))

    def _below(self, expr):
        """Atomic name for expr in a right-hand position (name ⊑ expr)."""
        if isinstance(expr, Const):
            return self._concept_name(expr)
        key = ("below", str(expr))
        if key not in self._memo:
            self._memo[key] = a = self._gen()
            self._sub_atom_expr(a, expr)
        return self._memo[key]

    def _above(self, expr):
        """Atomic name for expr in a left-hand position (expr ⊑ name)."""
        if isinstance(expr, Const):
            return self._concept_name(expr)
        key = ("above", str(expr))
        if key not in self._memo:
            self._memo[key] = a = self._gen()
            self._sub_expr_atom(expr, a)
        return self._memo[key]

    # -- compilation to Datalog ---------------------------------------------

    def datalog(self):
        """The completion calculus as a Datalog program (AST clauses).

        Facts encode the normalised TBox; the rules are the completion
        rules (CR1–CR6 plus reflexivity, and CR7 and CR8 if the ontology
        has something for them to read).  subs(C, D) in the fixpoint
        means C ⊑ D."""
        def atom(pred, *names):
            return Atom(pred, tuple(Const(n) for n in names))

        names = sorted(self.concepts) + (["bot"] if self.disjoint else [])
        clauses = [Rule(atom("concept", c), ()) for c in names]
        clauses += [Rule(atom("isa2", a, b, "bot"), ()) for a, b in self.disjoint]
        for form in ("isa1", "isa2", "isa_some", "some_isa", "subrole",
                     "chain"):
            clauses += [Rule(atom(form, *axiom), ())
                        for axiom in getattr(self, form)]

        C, D, D1, D2, Dp, E, R, S, T = (
            Var(n) for n in ("C", "D", "D1", "D2", "Dp", "E", "R", "S", "T"))
        lit = lambda pred, *args: Literal(Atom(pred, tuple(args)))
        clauses += [
            # every concept subsumes itself
            Rule(Atom("subs", (C, C)), (lit("concept", C),)),
            # CR1: climb told inclusions
            Rule(Atom("subs", (C, E)),
                 (lit("subs", C, D), lit("isa1", D, E))),
            # CR2: two subsumers combine through a conjunction axiom
            Rule(Atom("subs", (C, E)),
                 (lit("subs", C, D1), lit("subs", C, D2),
                  lit("isa2", D1, D2, E))),
            # CR3: a subsumer with an existential creates a role link
            Rule(Atom("link", (C, R, E)),
                 (lit("subs", C, D), lit("isa_some", D, R, E))),
            # CR4: a role link whose target is subsumed appropriately
            Rule(Atom("subs", (C, E)),
                 (lit("link", C, R, D), lit("subs", D, Dp),
                  lit("some_isa", R, Dp, E))),
            # CR5/CR6 (EL⊥): ⊥ is below everything; ∃r.⊥ is ⊥
            Rule(Atom("subs", (C, E)),
                 (lit("subs", C, Const("bot")), lit("concept", E))),
            Rule(Atom("subs", (C, Const("bot"))),
                 (lit("link", C, R, D), lit("subs", D, Const("bot")))),
        ]
        # CR7: a link through a role is one through every wider role
        if self.subrole:
            clauses.append(Rule(Atom("link", (C, S, E)), (
                lit("link", C, R, E), lit("subrole", R, S))))
        # CR8: two links end to end make a third
        if self.chain:
            clauses.append(Rule(Atom("link", (C, T, E)), (
                lit("link", C, R, D), lit("link", D, S, E),
                lit("chain", R, S, T))))
        return clauses

    def emit(self):
        """The compiled program as Datalog text — runnable by datalog.py."""
        return "\n".join(str(c) for c in self.datalog()) + "\n"

    # -- classification -----------------------------------------------------

    def saturate(self):
        """CR1-CR8 as an indexed worklist saturation -- the same calculus
        datalog() compiles, evaluated natively.  Returns {concept: set of
        subsumers, itself included}; "bot" in S(C) marks C unsatisfiable.
        The tests hold it equal to the compiled path."""
        concepts = set(self.concepts) | ({"bot"} if self.disjoint else set())

        def index(pairs):
            out = defaultdict(list)
            for key, value in pairs:
                out[key].append(value)
            return out

        by_sub, wider = index(self.isa1), index(self.subrole)
        conj = index(pair for a, b, e in self.isa2 + [
            (a, b, "bot") for a, b in self.disjoint]
            for pair in ((a, (b, e)), (b, (a, e))))
        exist = index((a, (r, b)) for a, r, b in self.isa_some)
        some_isa = index(((r, a), b) for r, a, b in self.some_isa)
        begins = index((r, (s, t)) for r, s, t in self.chain)
        ends = index((s, (r, t)) for r, s, t in self.chain)
        S = {c: {c} for c in concepts}
        links = defaultdict(set)        # (concept, role) -> targets
        incoming = defaultdict(set)     # concept -> {(source, role)}
        work = [(c, c) for c in concepts]
        joined = []                     # links not yet followed

        def add(c, d):
            if d not in S[c]:
                S[c].add(d)
                work.append((c, d))

        def link(c, r, e):
            if e not in links[c, r]:
                links[c, r].add(e)
                incoming[e].add((c, r))
                joined.append((c, r, e))

        while work or joined:
            if joined:
                c, r, e = joined.pop()
                for dp in list(S[e]):
                    for f in some_isa.get((r, dp), ()):
                        add(c, f)
                if "bot" in S[e]:
                    add(c, "bot")
                for s in wider.get(r, ()):
                    link(c, s, e)
                for s, t in begins.get(r, ()):
                    for e2 in list(links.get((e, s), ())):
                        link(c, t, e2)
                for r0, t in ends.get(r, ()):
                    for c0, r1 in list(incoming.get(c, ())):
                        if r1 == r0:
                            link(c0, t, e)
                continue
            c, d = work.pop()
            for e in by_sub.get(d, ()):
                add(c, e)
            for d2, e in conj.get(d, ()):
                if d2 in S[c]:
                    add(c, e)
            for r, e in exist.get(d, ()):
                link(c, r, e)
            for c2, r in incoming.get(c, ()):
                for f in some_isa.get((r, d), ()):
                    add(c2, f)
                if d == "bot":
                    add(c2, "bot")
            if d == "bot":
                for e in concepts:
                    add(c, e)
        return S

    def classify(self, fast=False):
        """{named concept: set of named strict subsumers}."""
        if self._supers is None:
            if fast:
                S = self.saturate()
            else:
                engine = Engine(Program(self.datalog()))
                engine.run()
                S = defaultdict(set)
                for c, d in engine.rels["subs"]:
                    S[c].add(d)
            self._unsat = {c for c in self.named if "bot" in S[c]}
            self._supers = {        # ⊥ sits below all, so say nothing of it
                c: set() if c in self._unsat else (S[c] & self.named) - {c}
                for c in self.named}
        return self._supers

    def unsatisfiable(self):
        """Named concepts subsumed by ⊥ (only possible with disjoint/2)."""
        self.classify()
        return self._unsat

    def direct_subsumers(self):
        """The transitive reduction of classify(): for each concept, its
        immediate parents in the discovered hierarchy."""
        supers = self.classify()
        out = {}
        for c, sup in supers.items():
            out[c] = {d for d in sup
                      if not any(e != d and d in supers[e] and e not in supers[d]
                                 for e in sup)}
        return out

    def equivalences(self):
        supers = self.classify()
        return sorted({tuple(sorted((c, d)))
                       for c, sup in supers.items()
                       for d in sup if c in supers[d]})

def load(text):
    return Ontology.from_text(text)

# ---------------------------------------------------------------------------
# CLI
# ---------------------------------------------------------------------------

@cli
def main(argv=None):
    ap = argparse.ArgumentParser(
        description="Classify an EL ontology by compiling subsumption "
                    "to Datalog.")
    ap.add_argument("file", help="ontology file (isa/2, define/2 facts)")
    ap.add_argument("-q", "--query", action="append", default=[],
                    metavar="CONCEPT",
                    help="print all subsumers of one concept (repeatable)")
    ap.add_argument("--emit", action="store_true",
                    help="print the compiled Datalog program and exit")
    ap.add_argument("--fast", action="store_true",
                    help="classify by native saturation instead of the "
                         "compiled Datalog program (same result; the "
                         "tests hold the two equal)")
    args = ap.parse_args(argv)

    ont = load(read_program(args.file))
    if args.emit:
        sys.stdout.write(ont.emit())
        return 0
    t0 = time.perf_counter()
    supers = ont.classify(fast=args.fast)
    elapsed = time.perf_counter() - t0
    print("(classified in %.3fs via %s)" % (
        elapsed, "native saturation" if args.fast
        else "the compiled Datalog program"))
    direct = ont.direct_subsumers()

    if args.query:
        for c in args.query:
            if c not in supers:
                print("error: unknown concept %r" % c, file=sys.stderr)
                return 1
            names = (["⊥   (unsatisfiable)"] if c in ont.unsatisfiable()
                     else sorted(supers[c]) or ["(none)"])
            print("%s  ⊑  %s" % (c, ", ".join(names)))
        return 0

    told = ont.told
    inferred = 0
    print("Classification (%d named concepts):" % len(supers))
    for c in sorted(direct):
        if c in ont.unsatisfiable():
            print("  %-14s ⊑  ⊥   (unsatisfiable)" % c)
            continue
        if not direct[c]:
            print("  %-14s (top of hierarchy)" % c)
            continue
        parts = []
        for d in sorted(direct[c]):
            if (c, d) in told:
                parts.append(d)
            else:
                parts.append(d + "*")
                inferred += 1
        print("  %-14s ⊑  %s" % (c, ", ".join(parts)))
    for c, d in ont.equivalences():
        print("  %-14s ≡  %s" % (c, d))
    if inferred:
        print("  (* = inferred by the classifier, not stated)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
