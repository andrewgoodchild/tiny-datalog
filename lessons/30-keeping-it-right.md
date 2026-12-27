# Lesson 30 — Keeping it right: repair the answers, refuse the change

> Needs lessons 3, 10 and 28. Lesson 10 repairs answers after a change,
> for rules without `not`. This one does it inside the database, for
> all of them.

Lesson 28 left two things undone. A row changes, and the database
evaluates everything again. A constraint is broken, and the database
mentions it. This lesson does both properly, and they turn out to be
one piece of work: to know what a change *does* is also to know what it
breaks.

Here is lesson 28's database again, with the severe advisory accepted:

```
$ rm -f /tmp/upkeep.db
$ python3 database.py programs/packages.dl --db /tmp/upkeep.db --load programs/packages.sql --table 'depends=dependencies(package, needs)' --table 'runs=services(name, package)' --table 'advisory=advisories(id, package, severity)' -u 'accepted(storefront, adv_7).' -q 'clear(S)'
...
?- clear(S)
   clear(status).
   (1 answer)
% 1 integrity constraint checked: none violated
```

The application drops the web framework's one dependency, and
`--trace` says what that did:

```
$ sqlite3 /tmp/upkeep.db "DELETE FROM dependencies WHERE package = 'http'"
$ python3 database.py --db /tmp/upkeep.db --trace -q 'uses(shop, tls)'
...
the stored answers were repaired:
  stratum 1 (affected, exposed, uses): 4 gone

?- uses(shop, tls)
   uses(shop, tls).
   (1 answer)
```

Four facts went. The shop still uses `tls`, by way of `payments`, and
that fact never left the table. The rest of the lesson is how the
database knew.

## The trouble with deleting

Insertion is easy, and lesson 10 has it: whatever is new must use
something new, so resume the semi-naive rounds from there.

Deletion is not. A fact that used the deleted one may have another
proof. You could look for one, but look where? On a cycle two dead
facts will each vouch for the other:

```prolog
path(X, Z) :- path(X, Y), edge(Y, Z).
edge(a, b).   edge(b, c).   edge(c, b).
```

Remove `edge(a, b)`. Is `path(a, b)` still true? Certainly, says the
rule: `path(a, c)` and `edge(c, b)`. And `path(a, c)`? Of course, from
`path(a, b)` and `edge(b, c)`. Neither is true. Counting the proofs of
each fact goes wrong in the same way, since each count stays at one.

Delete-and-rederive (DRed) avoids the question. It takes out everything
that had any proof through the deleted fact, then puts back what can be
proved from the rest. That is right, and on a well-connected graph it is
nearly everything, twice.

## Ask how old

The database already holds what settles it. Every fact has a stamp, the
round it arrived in, and lesson 28 reads proofs back by one rule: a
premise must be *older* than its conclusion. Use the same rule for
support:

> Keep a fact if some rule still derives it from facts older than
> itself.

`path(a, b)` came in round 1 and `path(a, c)` in round 2. So
`path(a, c)` is no support for `path(a, b)`, which goes, and then
`path(a, c)` has nothing older left either. A chain of ever older facts
cannot go round in a circle. It has to end, and it can only end at facts
that were stated.

A repair has two phases:

1. **Withdraw.** For each fact derived with the help of something that
   changed, ask the question above. If the answer is no, take the fact
   out, and ask about whatever *it* helped derive.
2. **Derive.** Run the rules from what is new. Also run them once for
   the facts just taken out, because the test was strict: a fact may
   still follow from facts *younger* than itself. If so it comes back,
   with a new stamp, after its new premises.

As SQL, the test is one `NOT EXISTS` for each rule that could give the
fact. This is the recursive rule's:

```sql
UPDATE dl_path SET stamp = :death
WHERE (c1, c2) IN (SELECT ...)      -- the facts to ask about
  AND NOT EXISTS (
    SELECT 1 FROM dl_edge AS t2 CROSS JOIN dl_path AS t1
    WHERE t2.c2 = dl_path.c2 AND t1.c1 = dl_path.c1 AND t2.c1 = t1.c2
      AND t1.stamp < dl_path.stamp)
```

How much does the age save? For ten single deletions from each graph, on
average:

| Graph | `path` facts | DRed takes out | A repair takes out | Really gone |
|---|---|---|---|---|
| 60 nodes, 150 random edges | 2,440 | 1,713 | 34 | 9 |
| grid, 8 by 8 | 1,232 | 154 | 9 | 9 |
| chain of 60 | 1,830 | 625 | 625 | 625 |

Where there are many routes, almost every fact has another one that is
just as short. On a chain nothing has, and nothing can be saved.

The idea is not new. Soufflé's incremental mode (Zhao and colleagues,
2021) keeps two numbers with each fact, the round it was first derived
in and how many ways it was derived *in that round*, which is to say
from older facts. That is the same test with the answer kept ready.
Here the count is not stored but asked for, one indexed lookup at a
time, so an ordinary evaluation costs nothing extra. RDFox goes another
way: its Backward/Forward algorithm (lesson 10) searches for a proof at
once and never puts anything back.

## `not`, one stratum at a time

Lesson 10 refused `not`, because under it the two directions cross:

| Under | a fact arrives | a fact goes |
|---|---|---|
| `p` | may prove something | may unprove something |
| `not p` | may unprove something | may prove something |

Handled all at once that is a tangle. Handled by strata it is a table
with four entries. When a stratum's turn comes, everything it may negate
lies below it and is final (lesson 3), so what arrived and what went are
two settled lists. Phase 1 starts from the entries that say *unprove*
and phase 2 from the ones that say *prove*. What the stratum itself then
gained and lost is the input to the next.

You can watch it cross. Replace the vulnerable library, and in stratum 1
`exposed` loses a fact, so in stratum 2 `clear` gains one:

```
$ sqlite3 /tmp/upkeep.db "UPDATE dependencies SET needs = 'bignum2' WHERE package = 'tls'"
$ python3 database.py --db /tmp/upkeep.db --trace -q 'clear(S)'
...
the stored answers were repaired:
  stratum 1 (affected, exposed, uses): 3 new, 5 gone
  stratum 2 (clear, open_issues): 1 new

?- clear(S)
   clear(status).
   clear(storefront).
   (2 answers)
```

**Aggregates** need less thought. A group is computed from finished
facts, so there are no cycles and no ages. List the groups that gained
or lost a member, and compute those again.

## Refusing

Every database lets you say what must not happen: `UNIQUE`,
`FOREIGN KEY`, `CHECK`. A write that breaks one is undone. A Datalog
constraint can say all three, and also things no `CREATE TABLE` can,
such as that no service may *reach* an unaccepted severe advisory,
through any number of dependencies.

`--enforce` turns the report into a refusal. Put the old library back,
switch it on, and try to take the acceptance away:

```
$ sqlite3 /tmp/upkeep.db "UPDATE dependencies SET needs = 'bignum' WHERE package = 'tls'"
$ python3 database.py --db /tmp/upkeep.db --enforce -u 'accepted(storefront, adv_7)~.'
constraint violated: :- exposed(S, A), advisory(A, _, V), V >= 9, not accepted(S, A).
   exposed(storefront, adv_7), advisory(adv_7, bignum, 9), 9 >= 9, not accepted(storefront, adv_7)
   (1 counterexample)
refused: this change was not made
$ python3 database.py --db /tmp/upkeep.db -q 'accepted(S, A)'
?- accepted(S, A)
   accepted(storefront, adv_7).
   (1 answer)
```

The setting is saved in the file, so it binds every program that changes
facts or rules through `Database`. From Python:

```python
from tiny_datalog.database import Database, Refused

with Database("packages.db") as db:
    db.enforce()
    try:
        with db.transaction():
            db.apply("accepted(storefront, adv_7)~.")
            db.apply("accepted(dashboard, adv_9).")
    except Refused as exc:
        exc.violations      # the constraints, with counterexamples
```

### Check the change, not the database

A constraint is a rule body, and checking it means running that body as
a query over everything. For every little write that would be absurd.
But the database was fine before. So a counterexample that is there now
must contain something that arrived, or a `not` whose fact went. The
repair has just listed both, and the check starts from there.

That idea is older than the word Datalog. Nicolas published it in 1982
for the constraints of relational databases, and Lloyd, Sonenberg and
Topor extended it to derived predicates with negation in 1987. With
200,000 rows in the database, adding one fact under enforcement takes
under two milliseconds.

### When, and whose

**At the end.** Moving a service to another package may take two writes,
with a broken state between them. So nothing is checked until the
outermost transaction ends. Until then `db.violations()` tells you how
things stand.

**Yours, not theirs.** The application that owns `dependencies` has
never heard of us, and can insert a row that breaks our rules. SQLite
will not ask first: a trigger is a few SQL statements, and these rules
need a loop. So that write stands, and the next question reports it.
What it does *not* do is block you. A transaction is refused for what it
breaks itself, never for what was broken when it began, even if it
mends that on the way and breaks it again. If the refusal
matters to the other application, it has to write through `Database`
too.

**One at a time.** SQLite lets one writer in at a time, so each check
sees every earlier change. A database that runs transactions side by
side needs more care, and exercise 5 shows why.

## What it is worth

Milliseconds, on an Apple M5 Max with Python 3.10 and SQLite 3.35
(`python3 benchmarks/repair.py` prints both tables of this lesson). The
supply chain has 4,000 packages, 200 services and some 370,000 derived
facts:

| Change | Answers touched | Repair | From nothing |
|---|---|---|---|
| a dependency removed | 73 | 5 | 900 |
| a service added | 3,016 | 19 | 900 |
| a service removed | 3,016 | 39 | 900 |
| an advisory withdrawn | 336 | 8 | 900 |
| a chain of 400, one more edge | 401 | 2 | 110 |
| a chain of 400, cut in the middle | 40,401 | 205 | 48 |

A repair costs what the change touches. The last row is the other side
of that. Cut a chain in half and half of all the facts go, in 200
rounds, each asked about first, and starting again is four times as
fast. Soufflé's authors met this in earnest, analysing programs where
one edit can move everything. Their answer is to give each update a time
limit and start from nothing when it runs out.

The first version was much slower than this, in a way worth knowing.
For "is there older support for `uses(s, p)`?" it read *everything `s`
uses*, 3,000 packages, and checked which of them need `p`. Read from
the other end, there are three packages that need `p`, and the question
is whether `s` uses one of those. Removing a service went from 483 ms to
39. Hu, Motik and Horrocks (2018) found that this "backward" question
dominates real deletions, and avoid asking it by keeping counts. Here it
is made cheap, by lesson 29's remedies: an index for either end, and
statistics to choose between them.

## Under the hood

`database/repair.py` is the lesson. The old and the new state share one
table while it runs, and the stamp tells them apart: below -1 for a fact
that has gone, above the last round there ever was for one that is new.
`PARTS` lists the conditions, and every join in the file is a rule body
with those conditions put in. `_withdraw` and `_derive` are the two
phases, `_unsupported` is the question about age, and `broken` is the
check.

Two stamps carry the news from one transaction to the next. A stored
fact that the answers do not reflect yet has the stamp `0.0`. In every
SQL comparison that equals 0, so a view made with `--sql` sees the fact
at once, and only `typeof` can tell the two apart. A fact retracted
since then has -2.

`why.py` needed one change. It used to insist that every premise be
older. After a repair a fact may rest on one from a lower stratum that
went and came back, and is now the younger of the two. So age is only
asked about within a stratum, and a premise from a lower one always
counts as earlier.

And the triggers still only say *that* a table changed. It is tempting
to have them write down which rows, but `INSERT OR REPLACE` removes a
row without firing the delete trigger. So `sources.py` compares the
table with the copy. That is one pass over the table, and only the
differences cost more than a look.

The tests make random changes to random programs, with `not`,
aggregates, constraints and a table of the application's, and after each
one hold the repaired answers to those of an engine that started from
nothing. They also hold every refusal to it: refused exactly when a
counterexample is there that was not there before.

## What it does not do

**It does not give up.** A change that moves most of the answers is
repaired all the same, at a few times the cost of starting again.

**It does not know which rows of your table changed,** and reads it all
to find out: about 0.15 seconds for 200,000 rows.

**New rules start again.** Changing the rules evaluates everything. A
rule added or removed could be repaired like a fact, and is not.

**It cannot stop the other application,** as above.

**It does not repair a stream.** Feldera and the DBSP theory behind it
(lesson 10) compile a program into one that turns changes into changes,
without ever asking a backward question. That is the shape to want when
changes never stop arriving.

## Proving it

Lesson 10 ended on a warning: take out less than DRed does, and its
proof breaks. This lesson takes out less, so it needs another proof. If
every fact that is kept still follows by some rule from kept facts
*older* than itself, then all of them are true
([`kept_hold`](../proofs/Proofs/Repair.lean)), and carrying on from them
ends where evaluating from nothing would
([`repair`](../proofs/Proofs/Repair.lean)). The trick is what to do
induction on. The old derivations are no use, since the change may have
broken any of them, but an age is a whole number and cannot fall for
ever. Leave the age out and the statement is false, and the
counterexample is the two facts that prove each other
([`without_age`](../proofs/Proofs/Repair.lean)). It is also enough to
start from what changed, both for the rules
([`where_to_start`](../proofs/Proofs/Repair.lean)) and for the
constraints ([`who_broke_it`](../proofs/Proofs/Repair.lean)). None of
this mentions `not`. It does not have to: with the strata below
finished, a rule with a `not` is, for given values, either there or not
there, so a change below is a change of rules.

## Exercises

1. In the packages database, delete the row that says `web` needs
   `http`. Which `uses` facts go, and which are asked about and stay?
   Predict what `--trace` prints, then try it.
2. A repair can still take out a fact and put it back. Find a graph of
   three edges, and one deletion, where `path(a, b)` does that. Why was
   the test right to be strict?
3. Suppose a fact that comes back kept its old stamp. Everything in
   phase 2 would still be right. What would go wrong, and when?
4. Write constraints for: a service runs one package only; every package
   that a service runs is listed; no package needs itself, however
   indirectly. Which of them could `CREATE TABLE` express? Then swap the
   packages of two services with the first one enforced.
5. A hospital wants somebody on call: `covered :- on_call(_).` and
   `:- hospital(_), not covered.` Ana and Raj are on call, and each
   signs off at the same moment, in two transactions. Why is that safe
   in SQLite? What happens in a database where each transaction works on
   a snapshot taken when it began?
6. `:- open_issues(S, N), N > 3.` is enforced over an aggregate. Which
   changes to `accepted` can break it, and which to `advisory`? Where
   does the check start?

Back to [the index](getting-started.md).
