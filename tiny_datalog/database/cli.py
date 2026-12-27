"""
cli.py — Database from the command line.  (Lesson 28)

    python3 database.py rules.dl --db shop.db \\
        --table 'depends=dependencies(package, needs)' -q 'exposed(S, C)'

The rules and the --table mappings are saved in the file, so the next
command needs only --db.  Without --db the database is in memory and is
gone when the command ends.
"""

from __future__ import annotations

import argparse
import os
import re
import sys

from tiny_datalog.core import (
    DatalogError, cli, format_fact, read_program, sort_key)
from tiny_datalog.datalog import _print_answers, _print_violations
from tiny_datalog.database.evaluate import sql_errors
from tiny_datalog.database.repair import Refused, Repair
from tiny_datalog.database.store import Database
from tiny_datalog.database.work import report

_TABLE = re.compile(r"\s*(\w+)\s*=\s*([^()]+?)\s*\(([^()]*)\)\s*")


def table_spec(text):
    """'depends=dependencies(package, needs)' as use_table's arguments."""
    m = _TABLE.fullmatch(text)
    if not m:
        raise argparse.ArgumentTypeError(
            "write it as 'predicate=table(column, column)', not %r" % text)
    return m.group(1), m.group(2), [c.strip() for c in m.group(3).split(",")]


def _print_rounds(evaluation):
    if isinstance(evaluation, Repair):
        print("the stored answers were repaired:")
        for stat in evaluation.stats:
            print("  stratum %d (%s): %s" % (
                stat["stratum"], ", ".join(stat["preds"]), ", ".join(
                    "%d %s" % (stat[k], k) for k in ("new", "gone", "back")
                    if stat[k]) or "nothing"))
        if not evaluation.stats:
            print("  nothing derived was touched")
        print()
        return
    for stat in evaluation.stats:
        print("stratum %d (%s):" % (stat["stratum"],
                                    ", ".join(stat["preds"])))
        for n, added in enumerate(stat["iterations"], 1):
            print("  round %d: %s" % (n, ", ".join(
                "+%d %s" % (k, p) for p, k in sorted(added.items()))
                or "no new facts"))
    print()


@cli
def main(argv=None):
    ap = argparse.ArgumentParser(
        description="Datalog rules over a SQLite database.")
    ap.add_argument("rules", nargs="?",
                    help="Datalog program (.dl); replaces the rules saved "
                         "in the database, and may be left out if it has "
                         "some")
    ap.add_argument("--db", default=":memory:", metavar="FILE",
                    help="the SQLite file (default: in memory)")
    ap.add_argument("--load", action="append", default=[], metavar="SQL",
                    help="first run this file of SQL, e.g. to make tables "
                         "(repeatable)")
    ap.add_argument("--table", action="append", default=[], type=table_spec,
                    metavar="PRED=TABLE(COL, ...)",
                    help="read a predicate's facts from columns of a table "
                         "(repeatable)")
    ap.add_argument("-u", "--update", action="append", default=[],
                    metavar="FACTS",
                    help="store facts, and retract `fact~.` ones, in the "
                         "order written, before answering (repeatable)")
    ap.add_argument("--enforce", action=argparse.BooleanOptionalAction,
                    help="from now on, refuse a change that breaks a "
                         "constraint; saved in the database like the rules")
    ap.add_argument("-q", "--query", action="append", default=[],
                    metavar="ATOM", help="query (repeatable)")
    ap.add_argument("-e", "--explain", action="append", default=[],
                    metavar="FACT",
                    help="why does this fact hold, or not? (repeatable)")
    ap.add_argument("-t", "--trace", action="store_true",
                    help="show the rounds, or the repair, if the answers "
                         "were not current")
    ap.add_argument("--statements", action="store_true",
                    help="print the SQL each round runs, and stop")
    ap.add_argument("--work", action="store_true",
                    help="print the rows each step of each rule's join went "
                         "through, the busiest rule first, and stop")
    ap.add_argument("--sql", metavar="PRED",
                    help="print one SQL query for a whole predicate, and "
                         "stop")
    args = ap.parse_args(argv)
    # read the files before touching the database
    scripts = [read_program(path) for path in args.load]
    rules = read_program(args.rules) if args.rules else None
    if rules is None and not os.path.exists(args.db):
        raise DatalogError("no rules: name a .dl file, or a --db that has "
                           "some saved")

    with Database(args.db) as db:
        with sql_errors():
            for script in scripts:
                db.connection.executescript(script)
        if rules is not None:
            db.set_rules(rules)
        for pred, table, columns in args.table:
            db.use_table(pred, table, columns)
        try:
            if args.enforce is not None:
                db.enforce(args.enforce)
            for script in args.update:
                db.apply(script)
        except Refused as exc:
            _print_violations(db.program.constraints, exc.broken)
            print("refused: this change was not made")
            return 3
        if args.statements:
            print(";\n\n".join(db.statements()) + ";")
            return 0
        if args.work:
            print("\n".join(report(db.work(), lambda pred:
                                   len(db.relation(pred)))).rstrip())
            return 0
        if args.sql:
            print(db.sql(args.sql) + ";")
            return 0

        for warning in db.warnings():       # evaluates, if need be
            print(warning, file=sys.stderr)
        if args.trace:
            if db.evaluation:
                _print_rounds(db.evaluation)
            else:
                print("nothing has changed: the stored answers are "
                      "current\n")
        for q in args.query:
            _print_answers(db._atom(q), db.answers(q))
        for q in args.explain:
            print("?- explain %s" % q.rstrip("."))
            for line in db.explain(q):
                print("   " + line)
        if not args.query and not args.explain:
            for pred in sorted(db.program.idb):
                rows = db.relation(pred)
                print("%% %s/%d (derived) — %d fact%s" % (
                    pred, db.program.arity[pred], len(rows),
                    "" if len(rows) == 1 else "s"))
                for tup in sorted(rows, key=sort_key):
                    print(format_fact(pred, tup))
                print()
        return 3 if _print_violations(db.program.constraints,
                                      db._counterexamples()) else 0


if __name__ == "__main__":
    sys.exit(main())
