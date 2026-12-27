# Proofs

The theorems behind the lessons, proved in [Lean 4](https://lean-lang.org).
Each lesson that has one ends with a paragraph, "Proving it", that gives
the idea and links here. Nothing in the course or the Python package
needs any of this.

## Checking them

With [elan](https://github.com/leanprover/elan), Lean's version manager,
installed:

```sh
cd proofs
lake build --wfail
```

The first run downloads the Lean version named in `lean-toolchain`. After
that a full build takes a few seconds. No library is used, only what comes
with Lean. If it builds, every theorem is proved: Lean has checked each
step, `--wfail` rejects a proof with a hole in it, and CI runs the same
command. VS Code with the Lean 4 extension shows what is left to prove at
each point of a proof, which is the best way to read one.

## Reading them

Start with [Basic.lean](Proofs/Basic.lean). A program with variables
stands for all its ground instances, so a rule is a head and a list of
body facts, and

```lean
inductive Holds (P : Program F) : DB F
  | rule (r : Rule F) : P r → (∀ b ∈ r.body, Holds P b) → Holds P r.head
```

says what a program derives: the head of a rule, once its whole body has
been derived. A proof of `Holds P f` *is* a derivation tree, the thing
`--explain` prints. Most proofs here go by induction on that tree.

The statement of a theorem is what to read with care. Lean guarantees the
proof, and nobody but the reader can say whether the statement means what
the lesson claims.

## What is proved

| Lesson | File | In a sentence |
|---|---|---|
| 1 | [SafeRules](Proofs/SafeRules.lean) | A safe program makes no new values |
| 2 | [Fixpoint](Proofs/Fixpoint.lean), [SemiNaive](Proofs/SemiNaive.lean) | The rounds find the least model, semi-naive loses nothing, and rules without `not` finish |
| 3 | [Negation](Proofs/Negation.lean), [Strata](Proofs/Strata.lean) | Every stratification gives the same answers, and every stratified program finishes |
| 4 | [OpenWorld](Proofs/OpenWorld.lean) | Derived means true in every model; not derived means the rules are silent |
| 5 | [StableModels](Proofs/StableModels.lean) | A program with no stable model, one with two, and the well-founded model inside them all |
| 6 | [ForAll](Proofs/ForAll.lean) | "No counterexample" gives the largest subtype relation |
| 7 | [MagicSets](Proofs/MagicSets.lean) | The rewritten program answers the query the same way |
| 8 | [Semirings](Proofs/Semirings.lean) | Homomorphisms can be applied afterwards, and none leads from why to count |
| 9 | [Probability](Proofs/Probability.lean) | The best route is a lower bound; no formula gives "or"; witness sets are enough |
| 10 | [Incremental](Proofs/Incremental.lean) | Insertion and delete-and-rederive end where recomputing would |
| 11 | [HornClauses](Proofs/HornClauses.lean) | Resolution proves what bottom-up evaluation derives |
| 12 | [Subsumption](Proofs/Subsumption.lean) | The nine rules find every subsumption and only those |
| 13 | [Aggregation](Proofs/Aggregation.lean) | `min` is a stratified negation; new facts can take answers away; with any aggregates, a stratified program has one meaning |
| 14 | [Arithmetic](Proofs/Arithmetic.lean) | `X + 1` never finishes; with a limit it does |
| 15 | [Tabling](Proofs/Tabling.lean) | When no work is left, every table is complete |
| 16 | [Containment](Proofs/Containment.lean) | Containment is the existence of a homomorphism |
| 17 | [BodyOrder](Proofs/BodyOrder.lean) | The order of a body does not change the answers |
| 18 | [Defeasible](Proofs/Defeasible.lean) | Defaults never make a contradiction |
| 20 | [Authorization](Proofs/Authorization.lean) | Which way a policy fails, and why attenuation is safe |
| 21 | [PointsTo](Proofs/PointsTo.lean) | The analysis misses nothing a run can do |
| 22 | [Chase](Proofs/Chase.lean) | What the chase derives fits every model |
| 23 | [Time](Proofs/Time.lean) | The overlap test, and one value at a time |
| 25 | [RuleSearch](Proofs/RuleSearch.lean) | A longer body covers less |
| 26 | [Synthesis](Proofs/Synthesis.lean), [Sat](Proofs/Sat.lean) | No learned constraint rules out a solution, and splitting finds one if there is one |
| 27 | [Diagnosis](Proofs/Diagnosis.lean) | Under a wrong answer there is a wrong rule |
| 28 | [OneQuery](Proofs/OneQuery.lean) | Linear and non-linear `path` agree, and a shortcut that loses facts |
| 29 | [GenericJoin](Proofs/GenericJoin.lean) | Joining a variable at a time finds exactly the solutions |
| 30 | [Repair](Proofs/Repair.lean) | Keep what has older support, carry on, and the answers are right |

Lessons 0, 19 and 24 have no file. They tell the history, compare
neighbours, and put earlier lessons to work, and claim nothing new that a
proof could settle.

## Checking an engine's answers

The proofs above are about algorithms. [Checker.lean](Checker.lean) is
about answers. It takes a program and what some engine says follows from
it, and

```lean
theorem accepted_answers_are_right {c : Claim} (h : c.accepts = true) :
    ∀ f, c.has f = true ↔
      Aggregation.eval (meaning c.rules c.folds) c.levelOf f
```

says that if it accepts, those are the right answers, with none missing
and none too many. It never asks how the engine found them, so one proof
serves all seven:

```sh
cd proofs && lake build && cd ..
python3 proofs/check.py programs/family.dl
python3 proofs/check.py programs/family.dl --engine magic
```

It checks two things. Every answer must follow by some rule from answers
listed before it, which is lesson 30's idea and uses its theorem,
`kept_hold`. And running every rule once more must give nothing new. The
first says that nothing is wrong and the second that nothing is missing.
[check.py](check.py) works out the order and a rule for each fact, which
takes a search, and the search needs no proof. If it goes wrong, right
answers are refused, and wrong ones are still not accepted.

An aggregate gets no help. The checker finds every solution of the rule's
body among the answers, puts them in groups, and works out each value for
itself. `results_right` says that a group then has all its members, once
each, and that no other value would do. This is safe because a group is
read from lower strata, which are finished: lesson 13's `one_meaning`.

An engine also reports which integrity constraints are broken, and by
what. `counterexamples_are_right` says that the list it gives is the
whole list and nothing else, and `constraint_holds` that an empty one
means the constraint holds.

CI runs it on programs from the lessons, on random ones, and on a stored
database after each of many repairs (`tests/test_checker.py`). It also
changes one fact in right answers, or the last digit of one sum, or one
counterexample, and sees them refused. For a program that is not stratified and has no aggregates, `consistent_stable` is what remains: the answers
are a stable model (lesson 5), and there may be others.

## What is not

**The Python.** Nothing here says that `tiny_datalog/magic.py` always
carries out the rewriting proved in `MagicSets.lean`. The checker says
that an answer it gave is right, one run at a time. A slip in the code
shows when a run that is checked goes through it.

**What the checker takes on trust.** Lean, its compiler included. And the
way in: that `check.py` and [Main.lean](Main.lean) hand over the program
and the answers as they are. Both are short, and nothing in them is
proved. Read `total` in Checker.lean as well. It says what a sum of floats
*should* be, the exact sum rounded once to the nearest float, and it is a
definition, which the tests compare with what Python gives.

**What the checker does not cover.** It refuses `min` and `max` through
recursion (15), and sums where a float among very large integers has them
rounded before they are added.

**What "every program finishes" takes for granted.**
`stratified_terminates` covers `not`, comparisons and aggregates, as the
engine evaluates them: a stratum at a time, with each `not` answered from
the finished ones below, and an aggregate giving one fact for each group.
That the engine does so is for the tests. The theorem does not reach the
extensions that leave the language: `min` and `max` through recursion
(15), function symbols (11), invented values (22). For the last two it
would be false.

**Some theorems in the lessons**, each for a reason its lesson gives:

- *They need a model of computation first*: that termination is
  undecidable with function symbols or `+` (11, 14), that stable models
  are NP-hard to find (5), and that Generic Join runs within its bound
  (29).
- *They need mathematics Lean does not come with*: provenance polynomials
  as the free semiring (8), and the AGM bound itself (29).
- *They are long, and mostly bookkeeping*: full SLG resolution (15),
  Backward/Forward (10), weak acyclicity (22), and resolution with
  variables (11).
- *They are false*: that FOIL finds a good rule whenever there is one
  (25).

[Tantow and others](../lessons/references.md#proofs-in-lean) had the idea
of checking a real Datalog engine's answers with a checker that is itself
proved correct, before this folder did.
