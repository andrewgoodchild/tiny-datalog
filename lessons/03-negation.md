# Lesson 3 — Negation and stratification

Plain Datalog is *monotone*: adding facts can only add conclusions. Lots
of questions aren't like that. *Which nodes are unreachable? Which birds
can't fly? Who has no manager?* For those you need `not`.

## Negation as failure

```prolog
node(a). node(b). node(c). node(d).
edge(a, b). edge(b, c).
reach(a).
reach(Y) :- reach(X), edge(X, Y).
unreached(X) :- node(X), not reach(X).
```

`not reach(X)` succeeds when `reach(X)` is *not derivable* — negation as
failure, a closed-world reading: what I cannot prove, I take to be
false.  That reading is doing a lot of work, and it is safe only when
your data is genuinely the authority — [lesson 4](04-closed-and-open-worlds.md)
is about when it isn't, and what the alternative costs.
Here `unreached` = {d}.

In practice you should read `not` as a *filter*: build the positive
candidates first (`node(X)`), then exclude the ones some other relation
disqualifies. Written that way it feels no more exotic than SQL's `NOT
EXISTS` — and for one-shot filters against finished relations, it
isn't. The subtlety begins only when the relation you are excluding by
is still being computed, and everything below is about drawing exactly
that line.

Two ground rules come with it:

**Safety.** Every variable under `not` must be bound by a positive
literal in the same rule. `unreached(X) :- not reach(X).` is rejected —
"everything that isn't reachable" over an open universe of constants is
not a well-defined relation. The `node(X)` literal supplies the universe.

Safety also catches a subtler drafting mistake: a variable that appears
*only* under the `not`. `ok(P) :- member(P), not overdue(P, B).` is
rejected, and rightly, because it is ambiguous between "P has no
overdue loan at all" and "there is some book P doesn't have out" — two
different policies. The fix is to project first (`has_overdue(P) :-
overdue(P, _).`) and negate that. **Drafting habit: negate a
proposition about one thing; a spare variable under `not` means you
haven't finished modelling.** (Lesson 17 builds a whole policy around
this mistake.)

**Order of computation.** To evaluate `not reach(X)` you must be *done*
computing `reach`. If you check `not reach(d)` while `reach` is still
growing, you might say yes today and be wrong tomorrow.

## Stratification

That ordering requirement generalizes: slice the program into **strata**
so that each predicate's negated dependencies live in strictly lower
strata, then compute the strata in order, each to fixpoint. Run
`--trace` on `programs/cafe-foodary.dl` and you'll see the engine do
exactly this:

```
Stratification:
  stratum 1: eats_at_home/1, household_cooks/1
  stratum 2: conclusion1_violated/1, ..., eats_in_cafe/1
```

The classic non-monotone idiom this enables is **default reasoning**
(Tweety, `programs/tweety.dl`):

```prolog
bird(tweety). bird(opus). penguin(opus).
abnormal(X) :- penguin(X).
flies(X) :- bird(X), not abnormal(X).
```

Birds fly *unless proven abnormal*. Add a fact (`penguin(tweety)`) and a
conclusion (`flies(tweety)`) disappears — non-monotonicity, tamed by
stratification.

## A rule of thumb worth carrying

Not all negation costs the same. Negating a **base fact** is free:
`employed` is complete before evaluation starts, so `not employed(P)`
can be checked at any moment. Negating a **derived** predicate is what
forces an ordering, because the engine must finish computing that
relation before it can honestly say what is missing from it.

That is the whole content of stratification, and it is a useful thing
to know while writing rules: if every `not` in your program points at
input data, you will never see a stratification error. They appear
exactly when a rule asks about the absence of something the program
itself produces. (`programs/eligibility-stable.dl` and
`programs/eligibility-paradox.dl` are the same policy on either side
of that line.)

## When stratification fails

What if negation sits *inside* a recursive loop?
(`programs/win.dl`)

```prolog
move(a, b).  move(b, a).
win(X) :- move(X, Y), not win(Y).
```

"A position is winning if it has a move to a losing position." `win`
depends negatively on itself, no stratum ordering exists, and the engine
refuses:

```
REJECTED: program is not stratifiable — negation occurs inside a
recursive cycle: win --not--> win.
```

Note carefully what this does and doesn't mean. It's a *syntactic*
verdict: this engine's evaluation strategy can't order the computation.
It does **not** by itself mean the program is meaningless. This very
program has two perfectly sensible "solutions" ({win(a)} and {win(b)}).
Making that precise needs better semantics, which is Lesson 5.

Meanwhile the truly pathological case looks the same syntactically
(`programs/barber.dl`):

```prolog
person(barber). person(plato).
shaves(barber, X) :- person(X), not shaves(X, X).
```

The barber shaves exactly those who don't shave themselves. Does the
barber shave the barber? Russell's paradox as a Datalog program — also
rejected, and here the rejection is hiding something genuinely broken.
Lesson 5 separates the two cases.


## Under the hood: stratification is a graph problem

**Stratification is a graph problem** (`stratify` in `core.py`, which
every engine calls before it evaluates anything). Build predicate dependency edges,
find strongly connected components (Tarjan's algorithm, iterative so
Python's recursion limit never bites), and reject any negative edge
inside a component — that *is* "negation in a recursive cycle", and the
error message reconstructs the offending cycle by breadth-first search. Stratum numbers
then fall out by relaxation: strictly above what you negate, at least as
high as what you use.

A third case completes the gallery, and it is the one working
programmers hit most: a *legitimate universal condition* inside a
recursion, which looks like one of the above and is neither.
[Lesson 6](06-for-all.md) is entirely about it.

## Proving it

The engine picks one stratification out of many. Why does the choice not
matter? The obvious proof, comparing two evaluations stratum by stratum,
gets nowhere, because their strata do not line up. The trick is a
detour. Call a set of facts *stable* if it gives itself back when every
`not` is answered by looking in it (lesson 5 makes much more of this).
Evaluating by strata always gives a stable set
([`eval_stable`](../proofs/Proofs/Negation.lean)), and a stratified
program has only one
([`stable_unique`](../proofs/Proofs/Negation.lean)), so any two
stratifications give the same answers
([`any_stratification`](../proofs/Proofs/Negation.lean)). The step that
carries the weight is [`lower`](../proofs/Proofs/Negation.lean): a fact
depends only on `not`s about *strictly* lower strata. Change "strictly
lower" to "no higher" and Lean rejects the proof at that step, as it
should, since `p :- not p.` would then count as stratified. The other
thing to settle is that `not` cannot make a program run for ever. It
cannot, and neither can a comparison or an aggregate (lesson 13)
([`stratified_terminates`](../proofs/Proofs/Strata.lean)). All three are
answered from finished strata. So a `not` or a comparison only ever turns
a rule away, and lesson 2's argument goes through for what is left. An
aggregate may make a new value, a sum for one, but makes one for each
group, so every stratum starts from a finite list of facts and hands on
another.

## Exercises

1. Write `has_no_children(X)` over the family data from Lesson 1.
2. Compute nodes on *no* cycle: first `on_cycle(X)`, then negate it.
   How many strata does `--trace` report?
3. Take the win/move game and give it a move graph with no cycles (a
   chain of 4 positions). It stratifies? No — check with the engine, and
   work out why the *rules*, not the *data*, are what stratification
   looks at.

Next: [closed and open worlds](04-closed-and-open-worlds.md) — this
lesson taught the mechanics of `not`; the next is about what `not`
*assumes*. The cliffhanger above — rejected programs that are
nonetheless meaningful — resolves in
[Lesson 5](05-beyond-stratification.md), straight after.
