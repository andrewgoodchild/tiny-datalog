"""
sources.py — predicates read from tables of yours.  (Lesson 28)

    depends(P, L)   from   dependencies(package, needs)

The rows are copied into the predicate's own table (dl_depends) when the
answers are refreshed.  Joining your table directly would save the copy
and cost correctness, because an SQL column has opinions Datalog does
not share:

* a declared type converts what it is compared with, so a TEXT column
  finds '1' equal to 1;
* a collation such as NOCASE finds 'Ann' equal to 'ann';
* NULL is neither equal to nor different from anything.  A row with one
  in a column we read states no fact (lesson 4), so it is left out, and
  Database.warnings() counts how many were.

How does the store know when to copy again?  Anybody may change your
table, so three triggers on it mark the answers stale, and SQLite fires
them whichever program does the writing.  A view or a virtual table
cannot carry them and is read again for every question.
"""

from __future__ import annotations

import json

from tiny_datalog.core import DatalogError, _PREDICATE, check_text
from tiny_datalog.database.plan import columns, quoted, table_of


def source_sql(table, names):
    """The rows of a table, as facts: `+` drops a column's declared
    type, and COLLATE BINARY its own idea of equality."""
    cols = ["src." + quoted(n) for n in names]
    return "SELECT %s\nFROM main.%s AS src\nWHERE %s" % (
        ", ".join("+%s COLLATE BINARY AS c%d" % (c, i)
                  for i, c in enumerate(cols, 1)), quoted(table),
        " AND ".join("%s IS NOT NULL" % c for c in cols))


class Sources:
    """The datalog_sources table: which predicate is read from where."""

    def __init__(self, connection):
        self.db = connection

    def all(self):
        """{predicate: (table, [columns])}."""
        return {p: (table, json.loads(names)) for p, table, names in
                self.db.execute("SELECT * FROM datalog_sources "
                                "ORDER BY pred")}

    def find(self, pred, table, names):
        """The table and columns as the database spells them."""
        if not _PREDICATE.match(pred) or pred == "not":
            raise DatalogError("%r cannot name a predicate" % (pred,))
        if not names:
            raise DatalogError("%s needs at least one column of %s"
                               % (pred, table))
        kind = self.db.execute(
            "SELECT name FROM sqlite_master WHERE type IN ('table', 'view') "
            "AND name = ? COLLATE NOCASE", (table,)).fetchone()
        if not kind or table.lower().startswith(("dl_", "datalog_")):
            raise DatalogError("the database has no table %r to read" % table)
        # SQLite takes a quoted name it does not know for a string, so
        # look the columns up rather than trust the query to fail
        have = {d[0].lower(): d[0] for d in self.db.execute(
            "SELECT * FROM %s LIMIT 0" % quoted(kind[0])).description}
        for name in names:
            if name.lower() not in have:
                raise DatalogError("table %s has no column %r (it has %s)" % (
                    kind[0], name, ", ".join(have.values())))
        return kind[0], [have[n.lower()] for n in names]

    def set(self, pred, table, names):
        self.remove(pred)
        self.db.execute("INSERT INTO datalog_sources VALUES (?, ?, ?)",
                        (pred, table, json.dumps(names)))

    def remove(self, pred):
        for name in self._triggers(pred).values():
            self.db.execute("DROP TRIGGER IF EXISTS " + name)
        self.db.execute("DELETE FROM datalog_sources WHERE pred = ?", (pred,))

    # -- noticing changes ---------------------------------------------------

    @staticmethod
    def _triggers(pred):
        return {event: quoted("datalog_%s_%s" % (
            table_of(pred).strip('"'), event.lower()))
            for event in ("INSERT", "UPDATE", "DELETE")}

    def _watchable(self, table):
        """Can this carry triggers?  An ordinary table can."""
        row = self.db.execute("SELECT type, sql FROM sqlite_master WHERE "
                              "name = ?", (table,)).fetchone()
        return bool(row) and row[0] == "table" and not row[1].upper(
            ).startswith("CREATE VIRTUAL")

    def all_watched(self):
        return all(self._watchable(table)
                   for table, _names in self.all().values())

    # -- copying ------------------------------------------------------------

    def copy(self, stamp):
        """Every source's rows into its predicate's table."""
        for pred, (table, names) in self.all().items():
            self.db.execute("INSERT OR IGNORE INTO %s SELECT *, %d FROM (%s)"
                            % (table_of(pred), stamp,
                               source_sql(table, names)))
            self._check(pred, table, names, stamp)
            self._watch(pred, table)

    def compare(self, new, gone, stated):
        """Bring the copies up to date, and mark by its stamp every fact
        that came or went.  This reads each source from end to end, but
        only what differs costs anything after that.

        Could the triggers not say which rows changed?  Not reliably:
        INSERT OR REPLACE deletes the row it replaces without firing a
        DELETE trigger.  And a row that went may have a twin that still
        states the same fact, which takes a look at the table to know."""
        for pred, (table, names) in self.all().items():
            into, cols = table_of(pred), ", ".join(columns(len(names)))
            rows = source_sql(table, names)
            self.db.execute(
                "UPDATE %s SET stamp = ? WHERE stamp = -1 AND (%s) NOT IN "
                "(%s)" % (into, cols, rows), (gone,))
            for fact in stated:         # the rules' text states it still
                if fact.head.pred == pred:
                    self.db.execute(
                        "UPDATE %s SET stamp = -1 WHERE stamp = ? AND (%s) "
                        "= (%s)" % (into, cols, ", ".join("?" * len(names))),
                        (gone,) + tuple(a.value for a in fact.head.args))
            self.db.execute(
                "INSERT INTO %s SELECT *, ? FROM (%s) WHERE true "
                "ON CONFLICT DO UPDATE SET stamp = -1 WHERE stamp > 0 "
                "AND stamp < excluded.stamp" % (into, rows), (new,))
            self._check(pred, table, names, new)
            self._watch(pred, table)

    def _watch(self, pred, table):
        if self._watchable(table):
            for event, name in self._triggers(pred).items():
                self.db.execute(
                    "CREATE TRIGGER IF NOT EXISTS %s AFTER %s ON %s "
                    "BEGIN UPDATE datalog_meta SET value = 1 WHERE "
                    "key = 'stale' AND value = 0; END"
                    % (name, event, quoted(table)))

    def _check(self, pred, table, names, stamp):
        """Hold copied values to the rules every other fact obeys.  SQL
        picks out the few that need a look: blobs, infinities, and text
        that is not plain ASCII or has both kinds of quote."""
        for col, name in zip(columns(len(names)), names):
            for value, in self.db.execute(
                    "SELECT {0} FROM {1} WHERE stamp = ? AND ("
                    "typeof({0}) = 'blob' OR {0} "
                    "IN (9e999, -9e999) OR (typeof({0}) = 'text' AND ("
                    "length({0}) <> length(CAST({0} AS BLOB)) OR "
                    "{0} GLOB '*[^ -~]*' OR (instr({0}, '\"') AND "
                    "instr({0}, '''')))))".format(col, table_of(pred)),
                    (stamp,)):
                where = "column %s of table %s" % (name, table)
                if not isinstance(value, str):
                    raise DatalogError("%s holds %r, which is not a string "
                                       "or a finite number" % (where, value))
                check_text(value, "%s: %r" % (where, value))

    def left_out(self):
        """[(pred, table, columns, rows with a NULL)], where any."""
        out = []
        for pred, (table, names) in self.all().items():
            n, = self.db.execute("SELECT count(*) FROM %s AS src WHERE %s" % (
                quoted(table), " OR ".join(
                    "src.%s IS NULL" % quoted(c) for c in names))).fetchone()
            if n:
                out.append((pred, table, names, n))
        return out
