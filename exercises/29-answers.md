# Lesson 29 — answers

Runnable program: `exercises/29-answers.dl` (exercise 4).

**1. How many indexes.**

One, sorted by `B, C, A`. Looking up by `A`, and by `A` and `B`, are
leading parts of the order the relation is stored in, so they are free.
`{B}` is inside `{B, C}`, so one index does for both.

Two, once `{A, C}` is wanted. It neither contains `{B, C}` nor is
contained in it, and two such sets can never share an order: one that
starts with B and C in some order does not start with A and C.

```python
>>> from tiny_datalog.database.indexes import fewest_orders
>>> fewest_orders([{1}, {1, 2}, {0}, {0, 1}], width=3)
[(1, 2)]
>>> fewest_orders([{1}, {1, 2}, {0}, {0, 1}, {0, 2}], width=3)
[(1, 2), (0, 2)]
```

(`A` is no longer free-standing either way. The stored order covers it,
so nobody has to.)

**2. 161,700.**

A solution is a start, an end, and a place between them to cut the
path. That is a choice of 3 vertices out of 100, and
100 × 99 × 98 / 6 = 161,700. On a chain of 200 it is 1,313,400: twice
the chain, eight times the work, for four times the facts.

The count comes out exact because each solution is found once. With
both literals reading everything the round began with, a path cut into
two pieces that arrived in the same round would have been found twice.

The linear rule only cuts after the first edge, so it finds each path
of two or more edges once: 4,851.

**3. Everything is recalled.**

```
notify(C, Reason) :- visited(C, Shop), sold(Shop, P), recalled(P, Reason).
        10,000 rows  sold(Shop, P)        all of it
        10,000 rows  recalled(P, Reason)  by P
       600,000 rows  visited(C, Shop)     by Shop
       600,000 found, for the 1,000 facts of notify
```

Every visit really does meet 200 recalled products, so the body really
does have 600,000 solutions, and an order can only change how it gets
there. (SQLite 3.35 starts from the visits, and goes through 1,203,000.) But who is notified depends on the shop and not on which
product. Say so:

```prolog
blamed(Shop, Reason) :- sold(Shop, P), recalled(P, Reason).
notify(C, Reason)    :- visited(C, Shop), blamed(Shop, Reason).
```

The first rule goes through 15,000 rows and leaves 50 facts, the second
through 3,050 for the 1,000 customers: 18,050 where there were 620,000.
A set forgets how many reasons a fact had, and the sooner it can forget
the better. In a database this is called *early projection*. FlowLog
does it for you. Here, as in most engines, the author does.

**4. Never more than 2N√N.**

With 1,000 spokes `--work` shows `corner` filling from 3,000 edges to
6,000 facts, and the last rule going through 14,000 rows.

`corner` gets, for each edge from X to Y, the shorter of two lists:
where Y leads, and what leads to X. Call Y heavy if more than √N edges
leave it. Then:

- Edges to a light Y cost at most √N each, being at most the first
  list. There are at most N of them: N√N.
- There are fewer than √N heavy vertices, or they would have more than
  N edges between them. So each X has fewer than √N edges to heavy
  ones, and each costs at most the second list, the number of edges
  into X. Summing that number over every X counts each edge once, so
  the total is below √N × N.

For 3,000 edges that is about 330,000, and the hub is far below it.
The million rows of the plain join are above it, which is a proof that
the plain join is not worst-case optimal.

**5. Slow and optimal.**

No contradiction. The hub joins everything to everything: with 60
spokes there are 3,721 facts of `two` from 180 edges. An algorithm that
lists them has to take that many steps, and worst-case optimal says
only that it takes not many more than the largest answer possible. For
this body the largest answer is about N², and the plain join has that
bound too.

**6. A cycle of four.**

| Spokes | Edges | Diamonds | `sql` goes through | `generic` tries |
|---|---|---|---|---|
| 20 | 60 | 900 | 3,120 | 1,881 |
| 40 | 120 | 3,400 | 11,840 | 6,961 |
| 60 | 180 | 7,500 | 26,160 | 15,241 |

`generic` stays ahead by less than a factor of two, and it does not
grow. Here too the answer is large. N edges can form about N² cycles of
four, because the pair of edges A–B and D–C can be any two. Two-way
joins never hold more than about N² rows on the way, so for this rule
they already are worst-case optimal, up to a constant.

The triangle is special because its bound, N√N, is lower than what
joining two of its sides can produce. That gap is what Generic Join
closes. Where there is no gap, being cyclic is not enough.
