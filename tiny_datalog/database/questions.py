"""
questions.py — what can be asked of a Database.  (Lesson 28)

The half of Database that reads.  Every question first makes sure the
stored answers are those of the present facts and rules (`_current`, in
store.py), and then looks them up.
"""

from __future__ import annotations

from tiny_datalog.core import (
    Atom, Const, DatalogError, Literal, Rule, Var, check_query_atom, lint,
    match, parse, parse_goal, sort_key)
from tiny_datalog.datalog import (
    render_proof, violations, walk_proof, whynot)
from tiny_datalog.database.evaluate import Evaluator
from tiny_datalog.database.plan import (
    Params, columns, plan, storable, table_of)
from tiny_datalog.database.sources import source_sql
from tiny_datalog.database.view import single_query
from tiny_datalog.database.why import snapshot, step
from tiny_datalog.database.work import work


class Questions:
    """The part of Database that answers questions."""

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
        with self._current():       # which indexes depends on the sizes
            return Evaluator(self.connection, self.program).statements()

    def work(self):
        """The rows each step of each rule's join went through (work.py)."""
        with self._begin("IMMEDIATE"):
            # after a repair the stamps are not the rounds of one run
            if self._meta("repaired") or not self._is_fresh():
                self._evaluate()
            return work(Evaluator(self.connection, self.program))

    def sql(self, pred):
        """One query, for this file, that gives every fact of a predicate
        from the tables as they are when it runs, for CREATE VIEW.  Refused
        for rules that read their own recursion twice (see view.py)."""
        with self.transaction():
            arity, sources = self._arity(), self._sources.all()
            if pred not in arity:
                raise DatalogError("nothing defines %s" % pred)
            for p in arity:         # a query needs its tables to exist
                self._relation(p, arity[p])
        return single_query(self.program, pred, arity, lambda p: [
            source_sql(*sources[p]) if p in sources else
            "SELECT %s FROM main.%s WHERE stamp = 0" % (
                ", ".join(columns(arity[p])), table_of(p))])
