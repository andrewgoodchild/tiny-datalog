# Lesson 1 — Facts, rules, and queries

Datalog is a database query language that looks like logic. A program has
two ingredients:

- **Facts**: the data. `parent(abe, bob).` says the relation `parent`
  contains the pair (abe, bob). Facts are what a database calls rows.
- **Rules**: the reasoning. `grandparent(X, Z) :- parent(X, Y), parent(Y, Z).`
  says: *for any* X, Y, Z, if X is a parent of Y and Y is a parent of Z,
  then X is a grandparent of Z. `:-` reads as "if"; the comma reads as
  "and".

Relations defined only by facts are called **EDB** (extensional — the
input); relations defined by rules are **IDB** (intensional — derived).

## A first program

This ships as `programs/family.dl` (with an `ancestor` rule you'll meet
properly in Lesson 2); the heart of it:

```prolog
parent(abe, bob).
parent(abe, ann).
parent(bob, carl).
parent(ann, dana).

grandparent(X, Z) :- parent(X, Y), parent(Y, Z).
sibling(X, Y) :- parent(P, X), parent(P, Y).
```

```sh
$ python3 datalog.py programs/family.dl
% grandparent/2 (derived) — 2 facts
grandparent(abe, carl).
grandparent(abe, dana).

% sibling/2 (derived) — ...
```

Two things to notice:

1. **Variables range over everything.** The engine finds *all* ways to
   match the body against the data. This is a join: `grandparent` is the
   relational join of `parent` with itself.
2. **`sibling` has a bug**; it derives `sibling(bob, bob)`, because
   nothing stops X and Y being the same person. The fix is a comparison,
   `X != Y` at the end of the body, which [lesson 23](23-time.md)
   introduces properly; until then, sit with this example — being
   forced to notice what a rule *really* says is most of learning Datalog.

## Queries

```sh
$ python3 datalog.py -q 'grandparent(abe, X)' programs/family.dl
?- grandparent(abe, X)
   grandparent(abe, carl).
   grandparent(abe, dana).
   (2 answers)
```

A query is an atom with variables; the engine returns every match.
The right way to read it is as a question with a blank in it. A
variable is a placeholder, and `grandparent(abe, X)` asks "of whom is
abe a grandparent? — fill in X for me." A ground query like
`grandparent(abe, carl)` is the degenerate case: no blanks, so the
answer is just yes or no. And the answers are *bindings*, not merely
matches — the engine hands back the values that made the question true,
which is what lets one query's answers feed another rule's body.

That feeding is the quiet superpower. `grandparent` was itself derived,
from two uses of `parent` — a derived fact is a first-class citizen,
usable wherever a base fact is. Every later lesson is some elaboration
of that one loop: derive, then derive *from* what you derived.
Constants in the query act as filters.

## Asking why

Any derived fact can be interrogated, from your very first program:

```sh
$ python3 datalog.py --explain 'grandparent(abe, carl)' programs/family.dl
?- explain grandparent(abe, carl)
   grandparent(abe, carl)   [via grandparent(X, Z) :- parent(X, Y), parent(Y, Z).]
     parent(abe, bob)   (base fact)
     parent(bob, carl)   (base fact)
```

The tree names the rule that fired and the facts it consumed, all the
way down to what you typed in. Two things make this different from an
explanation you would write by hand: it is generated from the same work
that produced the answer, so it cannot disagree with it, and it costs
nothing extra to ask.

Use it whenever a result surprises you; it is the fastest debugging
tool in the repository, and it gets more interesting as the programs
do (recursive derivations nest, and negated conditions are shown as
explicitly as positive ones). The *Under the hood* section below says
how this file's machinery is built; the lessons that introduce new
machinery each end with one.

## How evaluation works (the short version)

The engine is **bottom-up**: it starts from the facts and applies every
rule in every possible way, adding new facts until nothing new appears —
the *fixpoint*. That's different from Prolog, which starts from a query
and searches top-down (and can loop forever; Datalog cannot — see the
next lesson).


## Under the hood: terms, tokens, safety

Each lesson ends by reading the piece of the implementation it used.
This one used the parser and the safety check. Both live in
`tiny_datalog/core.py`, the language that every engine and extension
shares; the evaluator that ran the program is `tiny_datalog/datalog.py`.

**Terms are frozen dataclasses.** `Var`, `Const`, `Struct`, `Atom`,
`Literal`, `Rule` are all immutable and hashable. That one decision does
a lot of quiet work: rules can live in sets (magic.py dedupes its output
that way), tuples of constants can key dictionaries, and nothing ever
mutates behind your back.

**The tokenizer is a single regex** of named alternatives — whichever
group matched *is* the token kind. The parser is textbook recursive
descent, one method per grammar rule; the whole grammar is six lines
in `_Parser`'s docstring.

**Safety is range restriction** (`validate`): every head variable,
every variable under `not`, and every variable in a comparison must be
bound by a positive body literal. This is what keeps every relation
finite. The same function enforces the function-symbol ban: the
Datalog boundary from Lesson 11 is four lines of `isinstance(a, Struct)`.

## Proving it

Safety is a check on how a rule is written. What it buys is a theorem: a
safe program never produces a value that is not written somewhere in it
([`nothing_from_nowhere`](../proofs/Proofs/SafeRules.lean)). The link
goes to a proof in Lean, a language where a proof is a program and the
compiler refuses a wrong one. Every lesson from here on that has
something to prove ends with a paragraph like this one, and
[proofs/](../proofs/README.md) says how to read and run them; the course
never depends on it. The proof follows a value backwards. Either the
rule's head spells it out, or a variable put it there, and then safety
says the same variable is in the body, so the value was already in an
earlier fact and the question repeats one step down. A derivation is
finite, so this ends at a constant in the program. Without safety there
is nothing in the body to follow, and the proof stops exactly there.

## Exercises

1. Add `cousin(X, Y)` — two people whose parents are siblings. Does your
   rule accidentally make people their own cousins? Why?
2. Add `aunt_or_uncle(X, Y)`. You'll need a body with three literals.
3. Predict the output of `-q 'parent(X, carl)'` before running it.
4. Design a comparison built-in (`X != Y`) for rule bodies: parser,
   safety rule (both operands must be bound — why?), and evaluation.
   The engine has one now, so write yours down first and then compare
   it with `core.py` (`body_order`, `holds`, and the comparison case in
   `validate`). Note how this lesson's `sibling` bug becomes fixable.

Next: [recursion](02-recursion.md), where rules refer to themselves and
Datalog earns its keep.
