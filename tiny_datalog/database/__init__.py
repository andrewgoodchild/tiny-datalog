"""Datalog in a database (lesson 28): facts and rules kept in a SQLite
file, with SQLite doing the joins.

    from tiny_datalog.database import Database

plan.py turns a rule body into a query, evaluate.py runs the queries to
a fixpoint (and is the `sql` engine of engines.py), and view.py writes a
predicate as one recursive query.  store.py is Database itself, with
sources.py (predicates read from tables of yours), why.py (proofs) and
cli.py beside it.
"""

from tiny_datalog.database.store import Database

__all__ = ["Database"]
