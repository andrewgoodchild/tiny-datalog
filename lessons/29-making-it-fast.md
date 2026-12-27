# Lesson 29 — Making it fast: count what a join goes through

> Needs lesson 28, and lesson 2's semi-naive evaluation. Lesson 7 met
> the question this one answers: what a single rule's join costs.

Lesson 28 gave the joins to SQLite, and most programs became ten to a
hundred times faster without anybody thinking. This lesson is about
the thinking: why a rule is slow, what an index can do about it, what
the order of the join can, and what neither can.

The example is a product recall. Tell every customer who visited a shop
that sold a recalled product:

```prolog
% programs/recall.dl
notify(C, Reason) :- visited(C, Shop), sold(Shop, P), recalled(P, Reason).
```

There are 3,000 visits, 10,000 lines of stock and one recall, and the
answer is 120 customers. None of those numbers tells you what the rule
costs. Run in the order it is written, it pairs every visit with
everything the shop sold, which is 600,000 rows, and then throws away
all but 120. Started from the recall, it goes through 123.

**A join costs what it goes through**, not what it reads or what it
returns. `--work` counts that, literal by literal, in the order SQLite
took them:

```
$ python3 database.py programs/recall.dl --load programs/recall.sql --table 'visited=visits(customer, shop)' --table 'sold=stock(shop, product)' --table 'recalled=recalls(product, reason)' --work
notify(C, Reason) :- visited(C, Shop), sold(Shop, P), recalled(P, Reason).
             1 rows  recalled(P, Reason)  all of it
             2 rows  sold(Shop, P)        by P
           120 rows  visited(C, Shop)     by Shop
           120 found, for the 120 facts of notify
```

One recall, two shops that sold it, 120 visits to those. The rest of
the lesson is what had to be in place for that to happen.

## An index is a sort order

"By P" means SQLite looked the shops up by product, and it can only do
that if `sold` is kept sorted by product somewhere. That is all an
index is: a copy of the relation in another order.

Each relation starts with one. The primary key of `sold(c1, c2)` keeps
it sorted by `c1`, then `c2`, so looking up by the first argument, or
by both, is free. Looking up by the second alone is not. A telephone
book will not find you a number's owner.

A longer key serves several lookups, provided each is a *leading part*
of it. The record types of lesson 6 look `field(S, F, T)` up in three
ways that the primary key does not serve: by `F`, by `F` and `T`, and
by `T`. That takes two indexes, not three:

```
$ python3 database.py programs/record-subtyping.dl --statements
CREATE INDEX IF NOT EXISTS dl_field_c2_c3 ON dl_field (c2, c3);
CREATE INDEX IF NOT EXISTS dl_field_c3 ON dl_field (c3);
...
```

Every index has to be built, stored, and kept up as facts arrive, so
fewer is better, and the fewest can be computed. Draw an arrow from
each set of columns to every larger set that contains it. A path
through the arrows is one index, because you can sort by the smallest
set first and append what each larger one adds. The question is then
how few paths cover all the sets. Dilworth settled it in 1950: as few
as the largest group of sets of which none contains another. Finding
them is a matching problem, twenty lines in `indexes.py`, and Soufflé
picks its indexes the same way.

### The column nobody asked for

One index in lesson 28 was wrong, in a way that gave right answers. A
recursive rule reads the growing relation with a condition on the
stamp:

```sql
FROM dl_memory AS t1, dl_reachable AS t2
WHERE t2.c2 = t1.c1
  AND t1.stamp = :now - 1
  AND +t2.stamp < :now;
```

The index on `reachable(c2)` finds the facts. It does not hold their
stamps. So for each one found, SQLite went back to the table and
searched again, to see how old it was. An index that answers the whole
question without that second trip is called **covering**, and all it
took was to put the stamp in the index too.

The program this showed up in is hmmer, the pointer analysis from
Soufflé's examples that `conformance/` runs: 52,000 facts in, and 1.1
million at the end. It took 37 seconds with lesson 28's evaluator and
takes 21 with this one's.

Part of the rest is a repair to semi-naive evaluation itself. A rule
with two recursive literals runs twice a round, once with the delta at
each. If both runs read everything else in full, two *new* facts that
join are found by both. So the literals to the left of the delta now
read `stamp < :now - 1`, what was known before the delta, and every
solution is found once. (`datalog.py` still finds it twice. The answers
are the same, which is why nobody noticed.)

## What an index cannot do

Twenty-one seconds is still slow, and there the counting is a relief,
because it says to stop looking for an index. The busiest rule of that
program has 23.4 million solutions, for 639,000 facts. Each fact is
derived 37 times over. Every solution has to be looked at, if only to
see that it is not new, and no index makes there be fewer of them.

You can see the same thing small. Lesson 2 had two rules for `path`,
with one recursive literal or with two, and noted that the second needs
far fewer rounds. On a chain of 100:

| Rule | Goes through | Finds | Facts |
|---|---|---|---|
| `path(X, Z) :- edge(X, Y), path(Y, Z).` | 9,801 | 4,851 | 4,950 |
| `path(X, Z) :- path(X, Y), path(Y, Z).` | 171,600 | 161,700 | 4,950 |

The second finds a path once for every place it could be cut in two.
Fewer rounds, and seventeen times the work.

The remedy for this kind of slowness is a different rule. That makes it
the author's business and not the engine's, and "found" against "facts"
is the pair of numbers to look at first. (Exercise 3 has a rule where
splitting it in two saves a factor of more than thirty.)

## The order

The recall was fast because the join started from the recall. Who
decided that?

SQLite did. It considers the possible orders and estimates each. But an
estimate needs something to go on, and by default it knows nothing
about a table's size: it assumes every table is large. On that
assumption all the orders look much alike, and what breaks the tie is
the order the rule was written in. Here is what lesson 28's evaluator
made of the same rule, written six ways:

| Written | Goes through |
|---|---|
| `visited` first | 603,120 |
| `sold` first | 10,122 |
| `recalled` first | 123 |

(The order of the other two made no difference.) Now it goes through
123 however you write it, and that took two changes.

**Tell SQLite the sizes.** Its `ANALYZE` command samples a table and
notes how many rows it has and how many share a value. `evaluate.py`
runs it on each relation a rule is about to join, once that relation is
finished.

**Have the right index waiting.** Knowing that it should start from the
recall was no use to SQLite when nothing was sorted by product.
Indexes were chosen by walking the body from the left, which is the
written order again, in disguise. The walk now starts from the delta,
or else from a literal with a constant in it, or else from the
smallest relation.

Neither works for a relation that is still being computed. Its size is
not known, and in a recursive program it is not even one number: round
2 and round 200 may want different orders. There the evaluator relies
on the delta being small, and starts from that.

This is the unsolved part of the subject. The FlowLog authors ran
Soufflé on 91 orders of the rules in three real programs, and 23 of
them did not finish in fifteen minutes. RecStep asks its database to
plan again every round, with fresh statistics. FlowLog trusts no
statistics: it reads the shape of the rule, and picks an order whose
*worst* case is least bad. Soufflé, unless told otherwise, uses the order you
wrote. With such an engine, everything lesson 17 says about putting the
selective literal first applies with interest.

## The join with no good order

Take a hub: one vertex, sixty others around it in a ring, and edges to
the hub and back.

```prolog
% programs/triangles.dl
triangle(X, Y, Z) :- edge(X, Y), edge(Y, Z), edge(Z, X).
```

```
$ python3 database.py programs/triangles.dl --work
triangle(X, Y, Z) :- edge(X, Y), edge(Y, Z), edge(Z, X).
           180 rows  edge(X, Y)  all of it
         3,840 rows  edge(Y, Z)  by Y
           180 rows  edge(Z, X)  by Z, X
           180 found, for the 180 facts of triangle
```

180 edges, 180 triangles, and 3,840 rows in between. Sixty vertices
lead to the hub and the hub leads to sixty, so there are 3,600 ways to
go through it, and very few of them close. With a thousand spokes it is
3,000 edges, 3,000 triangles, and a million rows in between.

There is an index for every step, and no other order to try. The three
literals are the same relation, and the body looks the same from each
of them. Whichever pair is joined first, its result is every path of
two edges.

That is not SQLite's failing. For any plan that joins two relations at
a time, there is a graph of N edges on which it goes through about N²
rows. Yet a graph with N edges can never have more than about N√N
triangles (Atserias, Grohe and Marx showed how to compute such a bound
for any join, now called the **AGM bound**). At a million edges, that
is the difference between a billion steps and a trillion. A join
algorithm that keeps to the bound is called **worst-case optimal**, and
one order of two-way joins for all the data cannot be.

### Two choices

What would you do by hand? Given the edge from X to Y, the third corner
is one of the places Y leads to. It is also one of the places that lead
to X. *Either* list will do. If Y is the hub the first list is long,
but then the second is short.

So count, and take the shorter. That can be said in Datalog:

```prolog
% exercises/29-answers.dl, in part
leads_to(X, count(Y)) :- edge(X, Y).
led_from(Y, count(X)) :- edge(X, Y).

go_on(X, Y)   :- edge(X, Y), leads_to(Y, N), led_from(X, M), N <= M.
go_back(X, Y) :- edge(X, Y), leads_to(Y, N), led_from(X, M), N > M.

corner(X, Y, Z) :- go_on(X, Y), edge(Y, Z).
corner(X, Y, Z) :- go_back(X, Y), edge(Z, X).

triangle(X, Y, Z) :- corner(X, Y, Z), edge(Y, Z), edge(Z, X).
```

With a thousand spokes, `corner` has 6,000 facts where the plain join
went through 1,004,000 rows, and with four thousand SQLite takes 0.14
seconds instead of 2.2. It is still joining two relations at a time.
What changed is that there are now two plans, and each edge takes the
one that suits it. No single order could.

## One variable at a time

The general form of that trick is an algorithm, and it is shorter than
the rules above. Do not choose a relation. Choose a **variable**, find
a value for it that every literal can live with, and go on to the next
variable with that value fixed:

```
for x in  edge's first column  ∩  edge's second column:
    for y in  what x leads to  ∩  whatever leads anywhere:
        for z in  what y leads to  ∩  what leads to x:
            triangle(x, y, z)
```

Each `∩` is the choice from the last section. To intersect two sets, go
through the *smaller* and look each value up in the other. This is
**Generic Join** (Ngo, Ré and Rudra, 2013), and it keeps to the AGM
bound for every join, in whatever order the variables are taken.

The data structure is a **trie**, here nested dicts with a level per
variable. For `edge(X, Y)` with X first:

```python
{"hub": {"s1": {}, "s2": {}, "s3": {}},
 "s1":  {"s2": {}, "hub": {}}}
```

"What x leads to" is then `trie[x]`, already grouped, and its size is
`len`. It is the seventh engine:

```
$ python3 datalog.py --engine generic -q 'triangle(hub, s1, Z)' programs/triangles.dl
?- triangle(hub, s1, Z)
   triangle(hub, s1, s2).
   (1 answer)
```

It counts the values it tries. On the hub of a thousand spokes that is
10,001. Change one line, so that candidates come from the first literal
instead of from the one with fewest, and it is 1,008,001. That line is
the algorithm.

Seconds, facts already loaded, on an Apple M5 Max with Python 3.10 and
SQLite 3.35:

| Program | `seminaive` | `sql` | `generic` |
|---|---|---|---|
| hub, 1,000 spokes | | 0.13 | 0.012 |
| hub, 2,000 spokes | | 0.52 | 0.023 |
| hub, 4,000 spokes | | 2.2 | 0.048 |
| triangles in 3,000 random edges | 20.0 | 0.011 | 0.010 |
| `supply-chain.dl` | 0.53 | 0.018 | 0.028 |
| `path` over a chain of 400 | 6.7 | 0.14 | 0.26 |
| `family.dl` | 0.0001 | 0.0004 | 0.0001 |

Twice the hub, and SQLite takes four times as long where `generic`
takes twice. That is N² against N, and it is why plain Python comes out
45 times faster than compiled C. The two programs below the triangles
show the other half: on ordinary recursive rules, with nothing cyclic
in them, both do the same work and SQLite does it faster.
(`python3 benchmarks/generate.py hub 4000` makes the graph.)

## So why does your database not do this?

Because for most queries it would lose. When nothing in a body is
cyclic, a good order of two-way joins is already as good as it gets
(Yannakakis, 1981), and a trie on every relation costs more to build
than a hash table on all but one. The Free Join paper (Wang, Willsey
and Suciu, 2023) measured Generic Join as slower than ordinary joins on
most of a standard benchmark of acyclic queries.

They found something else too. On one *cyclic* query the ordinary join
did just as well, because no value in the data was much more common
than the rest. The table above has it as well: in random edges there
are no hubs, and SQLite does fine. It takes a cycle in the rule **and**
skew in the data. The title of the paper that explained all this is
*Skew Strikes Back*.

Several systems keep both kinds of join and choose for each part of a
query, Umbra among them. Free Join is one algorithm with the two as its
extremes. LogicBlox was built on a relative of Generic Join, Leapfrog
Triejoin, before anyone had proved it optimal. Bringing these joins to
Datalog on graphics processors, and across many machines, are both
papers from 2026.

Program analysis is where a Datalog user is most likely to need this.
When the FlowLog authors looked for rules that a bad join order ruins,
in two program analyses and a medical ontology, the ones they chose to
report on were all triangles.

## Under the hood

`database/indexes.py` is `fewest_orders`. The inner function, `match`,
is the classic augmenting-path step: to give a set a larger one to come
before, it may take one that is spoken for, if the previous owner can
be moved.

`database/evaluate.py` has the statistics, in `_measure`, and one more
thing that `--work` found. The first version of the hand-split triangle
rules was no faster than the plain ones. In round 1 `corner` is still
empty, so a rule reading it can derive nothing; SQLite did not know
that, and joined the other two literals first. A million rows went by
to be matched against no facts. `has_facts` now leaves such statements
out.

`database/work.py` records nothing during the run. The stamps already
have it. A fact stamped n was in the delta of round n + 1, so the joins
of all the rounds can be replayed as one query, with a table of round
numbers next to it. The tests hold the counts to those of an evaluation
that was watched.

`genericjoin.py` is `datalog.py`'s engine with one method replaced,
`substitutions`. The rounds, deltas, negation, aggregates and
explanations are inherited, so the tests can hold it to the same facts
in the same rounds. `_extend` is the algorithm, at twenty lines.

And the seventh engine paid its way at once. Until now only SQLite
could run the two large programs in `conformance/`. `generic` runs them
too, the larger in a second and hmmer in 37, so those answers are
checked by two engines that share no join code.

## What it does not do

**It does not plan inside the recursion.** One order per rule, chosen
before the first round.

**`--work` does not count building.** An index has to be sorted and a
trie filled before the first lookup. For a relation read once, that can
cost more than it saves.

**`generic` chooses its variable order by a rule of thumb.** Every
order keeps to the worst case. They still differ a good deal on data
that is not the worst.

**It is not one engine.** A real one would look at each rule and choose:
SQLite's joins for most, Generic Join for the cycles.

**The questions still get every answer.** Nothing here is goal-directed.
Lesson 7's magic sets reduce *which facts* are wanted, this lesson
reduces what each costs, and the two multiply.

## Proving it

Generic Join finds the solutions of a rule's body, all of them and
nothing else, whichever literal's values it goes through and in whatever
order it takes the variables
([`finds_the_solutions`](../proofs/Proofs/GenericJoin.lean)). So the
clever choice of the shortest list is only ever about speed. The trick
is to find what stays true on the way down
([`join_iff`](../proofs/Proofs/GenericJoin.lean)): every literal still
has some fact that agrees with all the values chosen so far. At the last
variable that is the definition of a solution. The other claim, that it
keeps to the AGM bound, is not proved. The bound comes out of linear
programming or the theory of entropy, so it needs real numbers and
logarithms, which Lean has only in its large mathematics library; and
"time" would need a machine whose steps can be counted. Dilworth's
theorem, which gives the fewest indexes, is provable but is not about
Datalog. The engine's own `--work` counts are the evidence offered here.

## Exercises

1. A relation `r(A, B, C)`, stored in that order, is looked up by `B`,
   by `B` and `C`, by `A`, and by `A` and `B`. How many more indexes
   does it need? And if some rule also looks it up by `A` and `C`?
2. The non-linear `path` finds 161,700 solutions on a chain of 100
   vertices. Where does exactly that number come from? What would it be
   on a chain of 200?
3. Suppose every one of the 5,000 products is recalled, for one and the
   same reason. What does `--work` say now? No order will help. Find
   two rules that do.
4. Run the hand-split triangle rules (`exercises/29-answers.dl` says
   how). Then show that `corner` can never have more than about 2N√N
   facts, whatever the graph. (Hint: call a vertex heavy if more than
   √N edges leave it. How many heavy ones can there be?)
5. `two(X, Z) :- edge(X, Y), edge(Y, Z).` Run it on the hub with
   `--engine generic`. Worst-case optimal, and as slow as anything
   else. Is that a contradiction?
6. A cycle of four: `diamond(A, B, C, D) :- edge(A, B), edge(B, C),
   edge(A, D), edge(D, C).` Compare `sql` and `generic` on hubs of
   different sizes. The rule is cyclic and the data is skewed. Why does
   `generic` not run away with it this time?

Next: [Keeping it right](30-keeping-it-right.md) — repairing the stored
answers after a change, and refusing the change that breaks a rule.
