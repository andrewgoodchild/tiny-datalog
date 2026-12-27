# Lesson 28 — Datalog in a database: take the rules to the data

> Needs lessons 2 and 3. One section leans on lesson 4 (what a null
> means), and lesson 10 is the sequel to another.

Every program so far carried its facts with it. Real facts are
somewhere else: in tables, in a database, being changed by programs
that have never heard of Datalog.

You can go and get them. `run_program(rules, facts=rows)` takes rows
from any query, and for a report that runs once a day it is the right
answer. It has three costs. The facts are a copy, and out of date from
the moment it is made. All of them come, whatever you go on to ask.
And the joins are then done by this course's nested loops, next door
to a system whose whole purpose is joining.

This lesson goes the other way and takes the rules to the data. That
is an old idea (deductive databases were the plan in the 1980s, lesson
0) and at present a busy one. Logica compiles a Datalog dialect to
SQL; Datomic built a database whose query language is Datalog; and two
2026 papers, DLSQL and SNaQL, have taken up the question of how much
of Datalog an ordinary SQL engine can be made to run, and how fast.

The database here is **SQLite**, because it comes with Python. The
rules are lesson 2's supply chain again:

```prolog
% programs/packages.dl, in part
uses(P, L) :- depends(P, L).
uses(P, L) :- depends(P, M), uses(M, L).

exposed(S, A) :- runs(S, P), uses(P, L), advisory(A, L, _).

:- exposed(S, A), advisory(A, _, V), V >= 9, not accepted(S, A).
```

There are no facts in that file. They are in `programs/packages.sql`,
in tables that belong to some other application and are shaped to suit
it:

```sql
CREATE TABLE dependencies (
  package  TEXT NOT NULL,
  needs    TEXT,                -- NULL: nobody has looked yet
  added_by TEXT
);
```

So somebody has to say which predicate is which table. That is
`--table`, and it is needed once: the mapping, like the rules, is
saved in the database file.

```
$ rm -f /tmp/packages.db
$ python3 database.py programs/packages.dl --db /tmp/packages.db --load programs/packages.sql --table 'depends=dependencies(package, needs)' --table 'runs=services(name, package)' --table 'advisory=advisories(id, package, severity)' -q 'exposed(S, A)'
warning: no fact or rule defines accepted/2, so it is empty (did you mean affected?)
warning: 1 row of dependencies left out of depends/2: NULL in package or needs
?- exposed(S, A)
   exposed(dashboard, adv_9).
   exposed(storefront, adv_7).
   (2 answers)
constraint violated: :- exposed(S, A), advisory(A, _, V), V >= 9, not accepted(S, A).
   exposed(storefront, adv_7), advisory(adv_7, bignum, 9), 9 >= 9, not accepted(storefront, adv_7)
   (1 counterexample)
```

From now on the file is enough. It holds the data, the rules, and the
answers.

## A rule is a join

Lesson 19 called a non-recursive rule a SQL view in different clothes.
Undress one. `exposed` has three body literals, so three tables; `P`
occurs twice and `L` twice, so two equalities; and the head picks two
columns:

```sql
SELECT t1.c1, t3.c1
FROM dl_runs AS t1, dl_uses AS t2, dl_advisory AS t3
WHERE t2.c1 = t1.c2
  AND t3.c2 = t2.c2
```

The whole translation is a short table:

| In the rule | In the query |
|---|---|
| a positive literal | a table in `FROM` |
| a variable's second occurrence | an equality in `WHERE` |
| a constant | an equality with it |
| a comparison | itself |
| `not p(X)` | `NOT EXISTS (SELECT 1 FROM p ...)` |
| the head | the `SELECT` list |
| two rules, one head | two queries, `UNION`ed |
| `count(X)` in the head | `GROUP BY` the other arguments |

Safety (lesson 3) turns up as something SQL would have insisted on: a
head variable no positive literal binds is a `SELECT` of a column that
does not exist.

What the table does not cover is recursion.

## Recursion is a loop around the join

Lesson 2's semi-naive evaluation says: join against what the last
round added, keep what is new, stop when nothing is. Each step is
something a database does well. "Join" is `SELECT`. "Keep what is new"
is `INSERT OR IGNORE` into a table whose primary key is the whole
fact. Only "stop when nothing is" has to come from outside, and that
is a `while` in Python.

`--statements` prints the SQL one evaluation runs. Here is the
recursive `uses` rule, first in full and then for the later rounds:

```
$ python3 database.py --db /tmp/packages.db --statements
...
INSERT OR IGNORE INTO dl_uses
SELECT t1.c1, t2.c2, :now
FROM dl_depends AS t1, dl_uses AS t2
WHERE t2.c1 = t1.c2
  AND +t2.stamp < :now;
...
INSERT OR IGNORE INTO dl_uses
SELECT t1.c1, t2.c2, :now
FROM dl_depends AS t1, dl_uses AS t2
WHERE t2.c1 = t1.c2
  AND t2.stamp = :now - 1;
...
```

The extra column is the design. Every fact is stored with a **stamp**,
the round it arrived in. `stamp = :now - 1` is then the delta, and
`stamp < :now` is everything known when the round began, so there are
no delta tables to fill, swap and empty. Put an index on the stamp and
SQLite starts each round from the new facts and looks up the rest,
which is what makes the evaluation *semi*-naive rather than naive with
a filter. (The `+` in the first query is a note to SQLite not to
bother with that index there, where it would match nearly every row.)

The loop is `datalog.py`'s, round for round, so it can be registered
as one more engine, the sixth, and held to the others' answers:

```
$ python3 datalog.py --engine sql --trace programs/even-odd.dl
Semi-naive evaluation:
  stratum 1 (even, odd):
    round 1: +4 odd
    round 2: +3 even
    round 3: +2 odd
    round 4: +1 even
    round 5: no new facts — fixpoint
```

The tests ask for more than the same answers. On the shipped programs
and a few hundred random ones, each fact must arrive in the same round
as it does in the base engine.

## Can it be one query?

SQL has had recursion since 1999. If the rules behind `exposed` were
one `WITH RECURSIVE` query, no Python would be needed at all: any
program that can talk to the database could run it. `--sql` writes it:

```
$ python3 database.py --db /tmp/packages.db --sql exposed
WITH RECURSIVE
...
"uses"(c1, c2) AS (
  SELECT c1, c2 FROM main.dl_uses WHERE stamp = 0
  UNION
  SELECT t1.c1, t1.c2
  FROM "depends" AS t1
  UNION
  SELECT t1.c1, t2.c2
  FROM "depends" AS t1, "uses" AS t2
  WHERE t2.c1 = t1.c2
),
...
SELECT * FROM "exposed";
```

(The first branch is for `uses` facts stated directly, of which this
database has none.) Put `CREATE VIEW exposed AS` in front and the
other application has a table called `exposed`, always current, with
an explanation available on request.

This works because the two recursions are the same algorithm. SQL
hands the recursive branch only the rows the previous step produced:
the delta. A 2026 post from the DuckDB developers calls that frontier
the operational core of semi-naive evaluation.

And there it stops. Point `--sql` at a program with a rule that reads
its own recursion twice:

```
$ python3 database.py programs/callgraph.dl --sql calls
error: pt cannot be one SQL query: this rule reads its own recursion 2 times, and SQLite allows one.  Rewrite it with one recursive literal, or let the evaluator run it: pt(V, H) :- vcall(S, _, _, V), calls(S, M), returns(M, R), pt(R, H).
```

The restriction is there for a reason you can work out from lesson 2.
With two recursive literals, a new fact can come from an old fact on
one side and a new one on the other. SQL's recursive branch sees only
the new ones, so it would quietly miss answers. Refusing is the honest
choice, and not everybody makes it. The SNaQL authors report that
PostgreSQL refuses such a query, and that DuckDB, Hyper, MonetDB and
ClickHouse run it and return an incomplete result.

**Mutual recursion** is refused by SQLite too, but can be worked
around. `even` needs `odd` and `odd` needs `even`; put both in one
table with a column saying which is which, and one recursive query
does for the pair:

```
$ python3 database.py programs/even-odd.dl --sql even
...
"odd|even"(tag, c1, c2) AS (
...
  SELECT 1, t1.c1, t2.c2
  FROM "odd|even" AS t1, "edge" AS t2
  WHERE t2.c1 = t1.c2
    AND t1.tag = 0
),
```

The rules still behave as two predicates. The database sees one.

Those are the two ways this is done in the field, and the recent
papers are about moving the boundary between them:

| Approach | Who | Trade |
|---|---|---|
| a loop outside, one statement per rule and round | RecStep (2019); `evaluate.py` | runs any stratified program; the loop needs a driver |
| one recursive query, linear rules only | DLSQL (2026); `view.py` | no driver, can be a view; no non-linear recursion |
| one recursive query for everything | SNaQL (2026) | encodes both the delta and the full relation as tagged rows of one recursive table |
| a new engine | Soufflé, FlowLog | full control, and your data has to move in |

## Three ways a table lies

A Datalog relation is a set of tuples and nothing more. A SQL table
has opinions about its columns, and three of them change answers.

**Types convert.** `severity` is declared `INTEGER`, so SQLite turns
whatever it is compared with into a number if it can. In the rules, 9
and `"9"` are different constants:

```
$ sqlite3 /tmp/packages.db "SELECT id FROM advisories WHERE severity = '9'"
adv_7
$ python3 database.py --db /tmp/packages.db -q 'advisory(A, _, "9")' -q 'advisory(A, _, 9)'
?- advisory(A, _, "9")
   (0 answers)
?- advisory(A, _, 9)
   advisory(adv_7, bignum, 9).
   (1 answer)
```

**Collations equate.** A column declared `COLLATE NOCASE` finds `Ann`
equal to `ann`. Two facts to Datalog, one row to `SELECT DISTINCT`.

**NULL is not a value.** One dependency in the file has a `NULL` where
the needed package should be. Lesson 4 has already settled what that
means: if you do not know a value, there is no fact. The row is left
out, and the warning above says so, because a security query that
silently skipped a package nobody had looked at would be a poor one.
(What should happen next is a rule: exercise 3.)

So `database.py` does not join your tables. It copies the columns you
named into tables of its own, whose columns have no declared type and
the plain collation, and joins those. The copy is the price of the
answers being the same as the other engines', and it is why this
section exists: every mistake above returns a plausible answer.

A fourth difference is a refusal. SQLite will order anything against
anything (`5 < 'a'` is true, since every number sorts before every
string). The course's engines call that an error, so the evaluator
first asks the database whether a rule is about to do it.

## Noticing that the data moved

The other application carries on. It replaces a library:

```
$ sqlite3 /tmp/packages.db "UPDATE dependencies SET needs = 'bignum2' WHERE package = 'tls'"
$ python3 database.py --db /tmp/packages.db --trace -q 'exposed(S, A)' -e 'exposed(storefront, adv_7)'
the stored answers were repaired:
  stratum 1 (affected, exposed, uses): 5 new, 7 gone
  stratum 2 (clear, open_issues): 1 new, 1 gone

?- exposed(S, A)
   exposed(dashboard, adv_9).
   (1 answer)
?- explain exposed(storefront, adv_7)
   exposed(storefront, adv_7) is not derived.  Per rule:
     via exposed(S, A) :- runs(S, P), uses(P, L), advisory(A, L, _).
       blocked at: advisory(adv_7, bignum2, _) -- no matching fact
% 1 integrity constraint checked: none violated
```

The storefront is clear, and nobody told Datalog anything. `--table`
had left three small **triggers** on `dependencies`, one each for
insert, update and delete, which set a flag. SQLite runs them whoever
does the writing. The next question found the flag set and brought the
answers up to date first. Ask once more and it need not:

```
$ python3 database.py --db /tmp/packages.db --trace -q 'clear(S)'
nothing has changed: the stored answers are current
?- clear(S)
   clear(status).
   clear(storefront).
   (2 answers)
```

The simplest strategy that is right would be to evaluate again from the
start, and that is what new rules get. A new fact gets a repair, which
touches only the answers that depend on it: 14 of them here. Lesson 10
does that for rules without `not`. [Lesson 30](30-keeping-it-right.md)
does it for all of them, in SQL, and until then you can take it that the
answers are the same ones. (Feldera is a whole company built on the
subject.)

You can also store facts of your own next to the mapped ones. The
violated constraint wanted a severe advisory *accepted* by somebody,
and no table has that, so it goes in here:

```sh
python3 database.py --db /tmp/packages.db -u 'accepted(storefront, adv_7).'
```

`-u` takes a script of additions and `fact~.` retractions, applied in
order and all or nothing. Three kinds of fact cannot be retracted, and
the refusal says which you have: a derived one (retract what it rests
on), one stated in the rules' text, and one that came from your own
table, which should be changed there.

## Why, without loading anything

`--explain` works on a stored database, and the stamp is the reason.
Lesson 2 ended with the rule that keeps a proof from going round in
circles: justify a fact only by facts derived in earlier rounds. That
is `stamp < 4`. So one step of a proof is one query per candidate
rule, in effect

```sql
SELECT ... FROM dl_depends AS t1, dl_uses AS t2
WHERE t1.c1 = 'shop' AND t2.c2 = 'bignum' AND t2.c1 = t1.c2
  AND t1.stamp < 3 AND t2.stamp < 3
LIMIT 1
```

and the cost of an explanation is the length of the proof, however
large the database is. A system that materialised its answers and
threw the rounds away would have to search.

## From Python

The command is a thin layer over one class:

```python
from tiny_datalog.database import Database

with Database("packages.db") as db:             # rules and data, as saved
    db.query("exposed(S, A)")                   # [{'S': ..., 'A': ...}, ...]
    db.explain("exposed(dashboard, adv_9)")     # lines; proof() gives data
    db.violations()

    with db.transaction():                      # all of it, or none
        db.add({"accepted": [("storefront", "adv_7")]})
        db.apply("accepted(dashboard, adv_9). accepted(storefront, adv_7)~.")
        if db.violations():
            raise ValueError("not like this")   # and nothing happened
```

(Lesson 30 has a switch that makes the last two lines unnecessary.)

`Database(path, rules)` replaces the rules, `use_table` is `--table`,
`sql(pred)` is `--sql`, and `connection` is the underlying `sqlite3`
connection for SQL of your own.

One object for facts, rules, questions and changes is the front door a
"Datalog database" needs, and the design takes a position on what is
behind it. The answers are kept as tables, beside the data, and not
computed per question. That suits rules asked more often than the data
changes. The opposite case (one question, much data, few of the
answers wanted) is what magic sets are for, and nothing stops the two
being combined: magic sets rewrite a program into a program.

## What it is worth

Seconds to evaluate, facts already loaded, on an Apple M5 Max with
Python 3.10 and SQLite 3.35:

| Program | Facts at the end | `seminaive` | `sql` |
|---|---|---|---|
| `family.dl` | 18 | 0.0001 | 0.0004 |
| `path` over a chain of 150 | 11,324 | 0.36 | 0.017 |
| `supply-chain.dl` | 8,766 | 0.53 | 0.018 |
| `path` over a chain of 400 | 80,199 | 6.7 | 0.14 |
| triangles in 3,000 random edges | 3,979 | 20.0 | 0.011 |

Try it: `--engine sql` works on any program in the course.

Two different things are being measured. SQLite's joins are compiled
code, and its joins are *indexed*. Taking the index lookups away (by
hiding every joined column behind a `+`) separates them: the supply
chain then takes 0.07 seconds, and the triangles 1.6. So compiled code
is worth a factor of 7 to 13, and the index is worth 4 on
one program and 150 on another. The first factor is a constant. The
second grows with the data, and it is the one to understand: a nested
loop looks at every edge to find the few that continue a path.

The external check moved too. `conformance/` had to leave out Soufflé's
two large examples, at 52,000 and 103,000 input facts, as hours of
nested loops. Through SQLite, the larger takes about a second and the
smaller 21 seconds, and both give the answers Soufflé gives.

Nothing here competes with a real Datalog engine, and SQLite is not
the database to try it with. For analytical engines the published
numbers are closer than you might guess. The SNaQL paper measures the
Umbra database, running generated SQL, at 3.8 times the speed of
Soufflé's default on the geometric mean of its eight workloads; on
programs with large mutually recursive groups it won only one of four.
The DLSQL paper has DuckDB at about Soufflé's speed on one thread and
two thirds of it on eight. Both are preprints, and each
measures its own authors' compiler.

## Under the hood

Open `tiny_datalog/database/`. Four files carry the lesson.

`plan.py` turns a rule body into a `Plan`: which relations are read,
which columns are equal, what is compared, what is absent. It holds no
SQL, and that is the point, because the same plan is written out three
ways: in a loop, in one query, and as a proof step. FlowLog and DLSQL
both have such a layer between the rules and the execution, for the
same reason at a larger scale.

`evaluate.py` is the loop: `_round` runs one statement per rule, and
`run` calls it until a round adds nothing. `check` is the question
about mixed comparisons. Aggregates are grouped by SQLite but folded
by `datalog.py`'s own `_fold`, passed in as a user-defined function,
so that a sum of strings fails in the same words everywhere.

`view.py` is the single query, with the fusing of mutual recursion in
`_group`.

`store.py` is `Database`, with its questions in `questions.py`, the
triggers in `sources.py` and the proof steps in `why.py`.

Writing it found two flaws in the older engines, both about sets
having no order. A sum of floats depends on the order of adding, so
two engines could disagree on `sum` in the last digit; `_fold` now
rounds once, at the end. And of several near misses, why-not reported
whichever came up first, which could change from run to run; it now
always reports the smallest.

## What it does not do

**It does not enforce constraints,** unless asked. A violated one is
reported, as everywhere in this course, and the change that caused it
stands. A database would refuse the commit. The Python example above
shows how to do so by hand, and lesson 30 how to have it done.

**It leaves the join order to SQLite,** which picks one from the
indexes and statistics it is given. When the order is wrong the
difference is hours: the FlowLog paper tried 91 join orders on Soufflé,
and 23 of them ran out of time. What to give it is the next lesson.

**It joins two tables at a time.** For the triangle query that is
known to be the wrong shape, by more than a constant. The next lesson
has the right one.

**A view is stricter than the loop.** A view cannot raise Datalog's
error for `5 < 'a'`, so the generated one provokes SQLite's own, and
may do so for a pair of values the loop would have filtered out first.
It also adds up floats in SQLite's way, which can differ in the last
digit.

**Integers have 64 bits** here, and any number of them in the rest of
the course. A larger one is refused, never rounded.

## Proving it

(This gives away exercises 2 and 4, so try those first.) The linear and
the non-linear `path` find the same facts
([`same_paths`](../proofs/Proofs/OneQuery.lean)), so rewriting one into
the other to please SQL is safe. The work is to show that a path
followed by a path can be rebuilt one edge at a time. The second theorem
is about a mistake. Give the non-linear rule to a recursive query that
reads only the last round's rows on both sides, and on a chain it finds
just the paths whose length is a power of two
([`powers_of_two`](../proofs/Proofs/OneQuery.lean)), so the path of
length three is lost, with no error
([`lost`](../proofs/Proofs/OneQuery.lean)). The trick is to prove more
than was asked: the missing path is hard to rule out alone, and easy
once you know every length there is. What is not proved is that the SQL
this lesson generates means what the rules mean. That would need
SQLite's behaviour written down in Lean, types and affinity included, so
it is tested against the other engines instead.

## Exercises

1. Translate `clear(S) :- runs(S, _), not affected(S).` into SQL by
   hand, then compare with `--statements`. Where did the `_` go?
2. `programs/callgraph.dl` cannot be one SQL query, and lesson 2's
   non-linear `path(X, Z) :- path(X, Y), path(Y, Z).` cannot either.
   One of the two can be rewritten so that it can. Which, how, and
   what stops the other?
3. The dependency nobody has looked at is left out, with a warning on
   stderr. Make it an answer: map a second predicate to the same
   table, and write rules for `unchecked(P)`, the packages with a
   `NULL`, and `uncertain(S)`, the services that run one or reach one.
4. Suppose the evaluator read the delta at *every* recursive literal
   of a rule, instead of one at a time with the others in full. Which
   programs would still be right? Give a chain of edges and the first
   `path` fact the non-linear rule would lose. Which systems named in
   this lesson make this mistake?
5. Copying your table costs time and space. Suppose the mapped columns
   were declared `INTEGER NOT NULL` with no collation, in a table
   whose rows are distinct. Is it safe to join it directly? What would
   the proof lose, and what would you put in its place?
6. `UPDATE dependencies SET added_by = 'mei'` changes nothing the rules
   can see. What does the next question do, and why? SQLite can fire a
   trigger `AFTER UPDATE OF package, needs`. What else would you have
   to be sure of before using it?

Next: [Making it fast](29-making-it-fast.md) — what a join costs, and
what can be done about it.
