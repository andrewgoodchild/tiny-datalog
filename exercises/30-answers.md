# Lesson 30 — answers

Runnable program: `exercises/30-answers.dl` (exercise 4).

**1. `web` without `http`.**

```
stratum 1 (affected, exposed, uses): 4 gone
```

`uses(web, http)` goes, and with it `web`'s two others, `tls` and
`bignum`. So does `uses(shop, http)`. Asked about, and kept, are
`uses(shop, tls)` and `uses(shop, bignum)`: each was derived with the
help of a fact that went, and each has another proof, by way of
`payments`, that is older than itself.

**2. Out and back.**

`edge(a, b)`, `edge(a, c)`, `edge(c, b)`, with the rules of the lesson,
and delete `edge(a, b)`:

```python
>>> from tiny_datalog.database import Database
>>> db = Database(rules="path(X, Y) :- edge(X, Y). "
...                     "path(X, Z) :- path(X, Y), edge(Y, Z).")
>>> db.add({"edge": [("a", "b"), ("a", "c"), ("c", "b")]})
3
>>> db.refresh()
>>> db.retract({"edge": [("a", "b")]})
1
>>> db.refresh()
>>> db.evaluation.stats
[{'stratum': 1, 'preds': ['path'], 'new': 0, 'gone': 0, 'back': 1}]
```

`path(a, b)` is still true, by way of c. But `path(a, c)` arrived in
round 1, the same round as `path(a, b)`, and the same age is not older.
The test cannot see the difference between this and two facts that
support each other. Following every such proof to its end could, and
that is what Backward/Forward does. Here the fact goes out, phase 2
derives it from `path(a, c)`, and it returns with a later stamp.

**3. The old stamp.**

The answers would be right, this time. But the stamp would be a lie. It
would say that `path(a, b)` is as old as before, when its only proof now
rests on a fact that is no older. The *next* repair would trust it. Give
`path(a, b)` its old stamp and another fact may count it as older
support, while its own proof runs through that fact: a circle, and two
dead facts keep each other, as in the lesson's example. `--explain`
fails sooner. It looks for premises older than the fact, finds none, and
has no proof to show for a fact that is there.

**4. Keys, and beyond.**

In `exercises/30-answers.dl`:

```prolog
:- runs(S, P), runs(S, Q), P != Q.

listed(P) :- package(P).
:- runs(_, P), not listed(P).

uses(P, L) :- depends(P, L).
uses(P, L) :- uses(P, M), depends(M, L).
:- uses(P, P).
```

The first is `PRIMARY KEY` and the second `FOREIGN KEY`. The third has no
`CREATE TABLE` form: a `CHECK` sees one row, and a cycle may take any
number of them.

The swap has to be one transaction, because after the first half of it
`one` runs either two packages or the same one as `two`. A script given
to `apply`, or to one `-u`, is a transaction:

```python
db.apply("runs(one, shop)~. runs(one, reports). "
         "runs(two, reports)~. runs(two, shop).")
```

Ask `db.violations()` half way through, inside `db.transaction()`, and it
may well list one. Only the end counts.

**5. Two people sign off.**

In SQLite the second transaction cannot begin until the first has ended.
It then sees that Ana has gone, that Raj going too would leave nobody,
and is refused.

With snapshots, each transaction sees the hospital as it was when it
began, with both on call. Each takes away one, checks, and finds the
other still there. They changed different rows, so there is no conflict
to notice, and both commit. Nobody is on call. This is **write skew**,
and it is why checking constraints yourself inside an ordinary
transaction is not enough on most databases. The remedies are to lock
what the check read, or to ask for `SERIALIZABLE` transactions, in which
PostgreSQL notices that each of the two read what the other wrote and
makes one of them start again.

**6. A limit on a count.**

`open_issues(S, count(A)) :- exposed(S, A), not accepted(S, A).` Under
the `not`, taking an acceptance *away* can break the limit, and adding
one cannot. An advisory added can break it, by way of `exposed`, and one
withdrawn cannot.

The check starts from the `open_issues` facts that are new. When a count
goes from 3 to 4, `open_issues(s, 3)` goes and `open_issues(s, 4)`
arrives, and that one fact is all the check has to look at. When it goes
from 5 to 4 the new fact breaks the limit as well, and the change is
refused, though it made things better. A constraint compares a state
with a rule, not with the state before.
