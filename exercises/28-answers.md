# Lesson 28 — answers

Runnable program: `exercises/28-answers.dl` (exercise 3).

**1. `clear`, by hand.**

```sql
INSERT OR IGNORE INTO dl_clear
SELECT t1.c1, :now
FROM dl_runs AS t1
WHERE NOT EXISTS (SELECT 1 FROM dl_affected AS n WHERE n.c1 = t1.c1);
```

The `_` left no trace, because a variable that occurs once asks for
nothing: it is a column nobody mentions. It is still there in the
sense that matters. A service running two packages matches the body
twice, and it is `OR IGNORE` that makes one fact of it. In an aggregate
rule the engine does keep the column: `count` counts body solutions,
and each value of `_` is a different one (lesson 13).

**2. Which one can be rewritten.**

`path`. Its two recursive literals join a relation with itself, and
"a path, then a path" reaches nothing that "an edge, then a path" does
not. So `path(X, Z) :- edge(X, Y), path(Y, Z).` gives the same facts
with one recursive literal. It takes more rounds (lesson 2: 16 against
6 on a 16-node chain).

`pt` in the call graph is different. What a variable points to decides
which method a call reaches, and which methods are reached decides
what variables point to. `calls` and `returns`-side `pt` are both
still growing when they meet in one rule, and neither can be replaced
by something finished. No general method exists to find out: whether a
Datalog program has an equivalent linear one is undecidable.

**3. Unknown, as an answer.**

```sh
$ python3 database.py exercises/28-answers.dl --load programs/packages.sql \
    --table 'depends=dependencies(package, needs)' \
    --table 'listed=dependencies(package)' \
    --table 'runs=services(name, package)' \
    -q 'unchecked(P)' -q 'uncertain(S)' -q 'unlisted(S)'
?- unchecked(P)
   unchecked(csv).
?- uncertain(S)
   uncertain(dashboard).
?- unlisted(S)
   unlisted(status).
```

`listed` reads only the `package` column, and a NULL elsewhere in the
row does not concern it. So `csv` is `listed` and not a `depends`.

Two things to notice. A package with one known dependency *and* one
NULL row would not be `unchecked` here. If your table can say that,
let SQL pick out the NULLs, `CREATE VIEW unresolved AS SELECT package
FROM dependencies WHERE needs IS NULL`, and map the view.

And `status`, which the lesson's program calls `clear`, runs a package
the table has no row for at all. `clear` meant "no path to an advisory
*in what we were told*". That is lesson 4's habit again: when you see
`not`, ask whose authority says this is absent.

**4. The delta on both sides.**

Every program whose rules have at most one recursive literal is still
right, since "each literal" is then "the literal".

With the non-linear rule on a chain, round 1 gives the paths of length
1. Round 2 joins those with each other and gives length 2. Round 3 has
only length 2 to work with and gives length 4. A path of length 3 is a
2 and a 1, and the 1 is no longer new. So on `edge(a, b). edge(b, c).
edge(c, d).` the lost fact is `path(a, d)`. Lengths 5, 6 and 7 go the
same way; only powers of two are found.

By the SNaQL authors' account, that is what DuckDB, Hyper, MonetDB and
ClickHouse do when given the non-linear rule as one recursive query.

**5. Joining your table directly.**

Not safe, though it takes a rarer mistake. Being `INTEGER` still
matters when the column is compared: against a string `"9"` from the
rules or from another predicate, SQLite converts the string and finds
them equal. (Nor does `INTEGER` promise integers. Unless the table was
declared `STRICT`, SQLite stores `'abc'` in it as text.) Writing
`+t.package` stops the conversion, and also stops the use of an index
on the column, which was the reason for joining directly.

The proof would lose the stamp. That part is easy to replace: a mapped
fact is always older than any derived one, so its condition can simply
be dropped. What is harder to replace is agreement. The stored answers
were derived from the table as it was, and the proof would read it as
it is. Between a change and the next evaluation, a proof step could
find that its premise is gone. The copy is a snapshot the answers are
true of.

**6. A change that changes nothing.**

It compares the table with its copy, finds no difference, and leaves the
answers alone. The trigger fires on any update of the table, and all it
records is that something happened.

`AFTER UPDATE OF package, needs` would skip this one. It fires when a
listed column is *named in the statement's* `SET`, and that is not the
same as "when its value changes". A generated column changes when the
columns it is computed from do, and nobody names it:

```sql
CREATE TABLE t (a, b, g AS (a || 'x'));
CREATE TRIGGER tr AFTER UPDATE OF g ON t BEGIN ... END;
UPDATE t SET a = 5;     -- g changes; tr does not fire
```

So you would have to know that no mapped column is generated. The
wasted look is the cheaper mistake.
