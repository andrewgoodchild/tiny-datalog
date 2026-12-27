"""
engines.py — the pluggable evaluation strategies, behind one interface.

The package has three tiers (core.py's docstring describes them).  This
file is the middle one made explicit: seven algorithms that answer the
*same* question — what follows from a stratified program? — and must
therefore give identical answers.  They differ only in how much work
they do and in which order:

    seminaive   bottom-up, re-joining only the last round's new facts
                (datalog.py — the base engine, and the reference)
    naive       bottom-up, re-joining everything every round
                (datalog.py --naive)
    magic       rewrite the program for the query, then run it
                bottom-up (magic.py — Lesson 7)
    tabling     top-down with a table of answers per subgoal
                (tabling.py — Lesson 15)
    slg         top-down with suspension and completion: SLG
                resolution (slg.py — Lesson 15)
    sql         semi-naive, with SQLite doing the joins
                (database/evaluate.py — Lesson 28)
    generic     semi-naive, joining one variable at a time instead of
                one relation at a time (genericjoin.py — Lesson 29)

The interface, which every entry of ENGINES follows:

    engine = ENGINES[name](clauses)   # clauses: a list of Rule, as from
                                      # core.parse; raises DatalogError
                                      # (StratificationError included)
                                      # if the program cannot be run
    engine.answers(atom)              # -> set of ground tuples matching
                                      #    a query Atom
    engine.counterexamples()          # -> the violated integrity
                                      #    constraints, as
                                      #    Engine._counterexamples gives
                                      #    them (datalog.violations
                                      #    tidies them for reporting)
    ENGINES[name].handles(clauses)    # -> False if this strategy cannot
                                      #    run the program at all

Integrity constraints change no answer, but every engine checks them.
Bottom-up, a constraint's body is one more join over the finished
database (Engine.violations).  The goal-directed engines ask it as one
more query: tabling.constraint_goals turns `:- body.` into a rule whose
head holds every variable the body binds, so each answer is a
counterexample, and nothing else calls it.

Every engine requires a *stratified* program — that is what makes their
answers comparable — and refuses another one with StratificationError.
`handles` is for the narrower, per-engine gaps.  Tabling and slg once
said False to an aggregate rule, until both learned to table
aggregation; today the one gap is sql's, which cannot hold an integer
of more than 64 bits.

SLG is the one engine that could run more: it computes the
well-founded model, so it has answers for unstratified programs too.
Here it is held to the registry's contract, where that model has no
undefined atoms and equals the stratified one; slg.py's own CLI runs
the rest.

Because the answers must agree, the registry doubles as a test oracle:
tests/test_differential.py and
conformance/run.py run every program through every engine that handles
it and demand the semi-naive answer from each.  `datalog.py --engine
NAME -q ATOM` picks one from the command line.

The extensions (semantics, semiring, incremental, defeasible, prolog,
subsumption, containment, chase) are deliberately not here: they ask
other questions — other semantics, weighted answers, updates, a
different logic, invented values — so "same answers as semi-naive" is
not their contract.
"""

from __future__ import annotations

from tiny_datalog.core import split_constraints, stratify, validate
from tiny_datalog.datalog import Engine, Program
from tiny_datalog.genericjoin import GenericJoinEngine
from tiny_datalog.magic import magic_query
from tiny_datalog.slg import SLGEngine
from tiny_datalog.tabling import (
    TabledEngine, constraint_goals, counterexamples)


class SemiNaive:
    """Bottom-up semi-naive evaluation: materialise every relation once,
    then answer each query by lookup.  The reference engine."""

    naive = False

    @staticmethod
    def handles(clauses):
        return True

    def __init__(self, clauses):
        self.engine = Engine(Program(clauses), naive=self.naive)
        self.engine.run()

    def answers(self, atom):
        return self.engine.answers(atom)

    def counterexamples(self):
        return self.engine._counterexamples()


class Naive(SemiNaive):
    """Bottom-up naive evaluation: the same fixpoint, reached by re-running
    every rule against the whole database each round (Lesson 2)."""

    naive = True


def magic_counterexamples(clauses):
    """Check a program's integrity constraints by magic sets: one
    rewriting per constraint, each for its own body's demand.  Shared
    with datalog.py's CLI, which never builds a Magic."""
    checked, goals = constraint_goals(clauses)
    return counterexamples(goals,
                           lambda goal: magic_query(checked, goal)[1])


class Magic:
    """Magic sets: rewrite the program for each query so that bottom-up
    evaluation derives only facts relevant to it, then run semi-naive on
    the rewritten program.  Aggregate predicates are computed in full."""

    @staticmethod
    def handles(clauses):
        return True

    def __init__(self, clauses):
        # check up front what the other engines check on construction:
        # the rewriting itself would quietly run an unstratified program
        # whose unstratified part a particular query never reaches
        checked = constraint_goals(clauses)[0]
        validate(checked)
        stratify(checked)
        # a query of an aggregate is answered in full, so the constraint
        # rules stay out of the program the queries see: a constraint
        # that fails to evaluate (3 > d) must not fail a query
        self.clauses = split_constraints(clauses)[0]
        self.with_constraints = clauses

    def answers(self, atom):
        # magic_transform checks the query atom against the program
        _engine, answers = magic_query(self.clauses, atom)
        return answers

    def counterexamples(self):
        return magic_counterexamples(self.with_constraints)


class Tabling:
    """Tabled top-down evaluation (iterative QSQR): one table of answers
    per subgoal, grown to fixpoint."""

    @staticmethod
    def handles(clauses):
        return True

    def __init__(self, clauses):
        self.engine = TabledEngine(clauses)

    def answers(self, atom):
        return self.engine.query(atom)

    def counterexamples(self):
        return self.engine.counterexamples()


class SLG(Tabling):
    """SLG resolution: tabling that suspends a call on an incomplete
    table instead of re-running it, and completes groups of tables off
    a stack.  On a stratified program every answer is true."""

    def __init__(self, clauses):
        # SLGEngine would run an unstratified program; the registry
        # promises to refuse one, as every other engine does
        stratify(clauses)
        self.engine = SLGEngine(clauses)

    def answers(self, atom):
        true, _undefined = self.engine.query(atom)
        return true


class SQL(SemiNaive):
    """Semi-naive evaluation compiled to SQL, one INSERT per rule and
    round, and run by SQLite (database/evaluate.py, Lesson 28)."""

    # sqlite3 is an optional part of Python: imported when asked for, so
    # that a build without it still has the other six

    @staticmethod
    def handles(clauses):
        from tiny_datalog.database.evaluate import SQLEngine
        return SQLEngine.handles(clauses)

    def __init__(self, clauses):
        from tiny_datalog.database.evaluate import SQLEngine
        self.engine = SQLEngine(Program(clauses))
        self.engine.run()


class Generic(SemiNaive):
    """Semi-naive evaluation with Generic Join, which is worst-case
    optimal, inside each rule (genericjoin.py, Lesson 29)."""

    def __init__(self, clauses):
        self.engine = GenericJoinEngine(Program(clauses))
        self.engine.run()


# name -> engine class; insertion order is the order tests and the CLI
# list them, reference first
ENGINES = {
    "seminaive": SemiNaive,
    "naive": Naive,
    "magic": Magic,
    "tabling": Tabling,
    "slg": SLG,
    "sql": SQL,
    "generic": Generic,
}
