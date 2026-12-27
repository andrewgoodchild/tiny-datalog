# Backlog

Loose ends: features the course has left out, refused with an error, or
handed to the reader as an exercise. Most of them were left out on
purpose, and the lesson cited says why. Taking one on usually means
updating that lesson's argument as well as the code.

## Tooling

Parked for now: the REPL and both debuggers below.

- **A REPL (interactive prompt).** The README lists it as a deliberate
  omission: "Run a file, or call it from Python." Nothing reads
  interactive input today. It could load a program, accept facts, rules
  and queries line by line, and switch between engines.
- **A step-through debugger.** [Lesson 15](lessons/15-tabling.md)
  ("The other reason top-down survives") says that turning
  `tabling.py` into a stepper "is an exercise in attaching a prompt to
  `_prove`." It shares most of its machinery with the REPL.
- **Mutation testing in CI.** `benchmarks/mutate.py` takes hours for
  the whole package, so it runs by hand, not in CI. At 0.7.0 it caught
  91%; most survivors are equivalent mutants or CLI printing. Running
  it on just the modules a pull request touches would fit in CI.
- **Indexes and join planning.** Every join is a nested loop and runs
  strictly left to right (README, [lesson 17](lessons/17-writing-rules.md)),
  except in the `sql` engine, where SQLite plans it (lesson 28), and in
  `generic`, which joins a variable at a time (lesson 29).
  This is also why the magic-sets timing in the README comes out the
  way it does.

## Proofs

`proofs/` covers the algorithms, not the code, and its README lists the
theorems left out and why. The nearest ones to add: Backward/Forward
(lesson 10), termination under weak acyclicity (lesson 22), and the
propagating variant of defeasible logic (lesson 18).

## Tabling

Done: `slg.py` (lesson 15) has suspend and resume, completion by
stack, local scheduling (a group completes as soon as its own work is
done), delay and simplify, and answer completion. It is checked
against `semantics.py`'s well-founded model on random unstratified
programs, and it is the fifth engine in `engines.py`
(`datalog.py --engine slg`). Both tabled engines table aggregation,
through an auxiliary table per aggregate rule, and `slg.py -s` adds
subsumptive tabling, served from any more general table, complete or
growing, through an index kept per pattern asked for.
Both keep their tables between queries (a table space), keep them
through a change to the facts by rebuilding only the tables that
read it, stopping at one that comes out unchanged (`apply`, `-u`:
incremental tabling, `tablespace.py`), eagerly or, with `--lazy`,
only when a query reads a stale table, and check integrity
constraints, each as one more query. Both run recursion through `min` and `max` by answer
subsumption (`lattice.py`): a table keeps the best answer per group,
for rules a monotonicity check accepts, predicates that recurse
through each other included, and a pair of rules that splits one test
into its two cases (the widest path's `min(B, W)`). Both explain their
answers from the tables (`-e`, `explain()`): each answer records the
clause and substitution of its first derivation, true or under a
condition. `slg.py` simplifies by worklist, each pass linear. It has a
higher line limit than the other modules' 500: 700.

Tried and dropped: sending an answer to its consumers again when it
turns from conditional to true. A `not` waits for its table to
complete, and simplification has settled every condition by then, so
nothing is decided sooner. Over 20,000 random unstratified programs
it happened 113 times, cut simplifications by 1.4%, and left delays
where they were (6,527, then 6,529).

Still open:

- **Answer subsumption, further.** The monotonicity check forgives one
  wrong-side test per read, and only when a partner rule negates it;
  a case split over two tests is refused, monotone or not. Predicates
  that recurse through each other must all take the same aggregate.
  Without arithmetic, lattices other than `min` and `max` (intervals,
  Lesson 13's sign lattice) cannot be written at all. `slg.py` keeps
  lattices to stratified programs.
- **Explanations, further.** `datalog.py --engine tabling` (or `slg`)
  still refuses `--explain`, though the engine could now answer it, and
  there is no why-not from the tables. A lattice answer's tree may run
  through values its table has since bettered; it is a proof, but not
  the shortest one.
- **Lazy rebuilding's bookkeeping.** `_settled` scans every stale
  table's read list each time one is rebuilt, quadratic in a large
  stale set; a map from each table to the stale tables reading it would
  make it linear.
- **SLG's other quadratic steps.** With simplification linear, a long
  cycle of `win` is dominated by resolving each call against every
  fact of its predicate (no index on facts, as in the bottom-up
  engines) and by `_closed_segment`'s scan of the stack.
- **A step-through debugger** on `slg.py` (parked, with the REPL):
  its suspended frames are already plain data, so stepping them may be
  easier than on `tabling.py`'s generators.

## Negation, aggregation and constraints in the other engines

- **Incremental maintenance under negation and aggregation**
  (`incremental.py`, [lesson 10](lessons/10-incremental.md)). It needs
  bookkeeping for each stratum. Such programs are refused today, except
  in a stored database, where `database/repair.py` does it (lesson 30).
- **Semirings and negation** (`semiring.py`, [lesson 8](lessons/08-semirings.md)).
  It is unclear what `not p` means when p carries a cost or a witness
  set. Positive programs only.
- **Semi-naive evaluation for semirings.** Deltas of semiring values
  need subtraction, which semirings don't have. That is the DBSP insight
  that lesson 10 discusses.
- **Stable-model and well-founded semantics with aggregates**
  (`semantics.py`). Refused as "still debated in the literature".
- **Stable-model search, further.** A SAT solver now proposes
  candidates and each refused one teaches it a loop formula
  ([lesson 5](lessons/05-beyond-stratification.md)), so the limit is
  the number of models, not of atoms. Still missing: the program is
  grounded in full first; `sat.py` learns nothing from its own dead
  ends (clingo's conflict-driven learning) and restarts from scratch
  for every proposal; and integrity constraints are still refused,
  where answer set programming would read `:- body.` as a filter on
  models (the lesson writes one as a deliberate paradox).
- **The chase** (`chase.py`, [lesson 22](lessons/22-knowledge-graphs.md))
  refuses negation, aggregates, comparisons and integrity constraints.

## Language limits

- **Arithmetic** (`Z = X + 1`). [Lesson 14](lessons/14-arithmetic.md)
  explains why it is left out: it can make a relation infinite. A
  bounded or guarded form could be a later lesson, as comparisons were.
- **The Prolog interpreter** (`prolog.py`) has no cut, no arithmetic and
  no I/O. Its negation as failure is a sub-proof with a depth bound.

## Description logic classifier

From [lesson 12](lessons/12-kl-one-subsumption.md), what ships is EL⊥.
Still missing:

- ⊤ (a universal concept);
- role hierarchies (`subrole(...)` is refused loudly), role chains and
  right identities. ELH with right identities is what SNOMED CT needs,
  and what ELK and Snorocket implement;
- nominals and datatypes;
- an ABox: the classifier reasons about definitions, never about
  individuals.

## Datalog in a database

From lessons [28](lessons/28-datalog-in-a-database.md),
[29](lessons/29-making-it-fast.md) and [30](lessons/30-keeping-it-right.md).

- **Knowing when to start again.** A repair is never abandoned, though
  one that moves most of the answers costs a few times what evaluating
  from nothing would. Soufflé gives an update a time limit.
- **Repairing a change of rules.** A rule added or removed evaluates
  everything, where it could be treated like a fact that came or went.
- **Which rows of a table changed.** A mapped table is compared with its
  copy from end to end. SQLite's session extension records changes, and
  Python does not expose it.
- **Planning inside the recursion.** A rule gets one join order, chosen
  before the first round, though round 2 and round 200 may want
  different ones. RecStep plans again every round; FlowLog picks an
  order that is never very bad.
- **One engine that chooses.** `sql` joins two relations at a time and
  `generic` one variable at a time, and nothing picks between them rule
  by rule, as Umbra does, or blends them, as Free Join does.
- **Goal-directed questions.** `Database` keeps every answer. Running
  the magic-sets rewriting through `evaluate.py` would answer one
  question without the rest.
- **Non-linear rules as one query.** SNaQL's encoding (delta and full
  relation as tagged rows of one recursive table) might fit in
  `view.py`, for engines that allow it.
- **Why-not without a copy.** `why.py` loads the whole database to
  explain an absence.
- **Other databases.** Only SQLite. The SQL is close to portable; the
  untyped columns are not.

## Finding and validating rules

From lessons [25](lessons/25-finding-rules.md),
[26](lessons/26-synthesis.md) and [27](lessons/27-validating-rules.md).

- **FOIL without comparisons or a stopping rule.** `foil.py` offers
  predicates and their negations, so `sibling` (which needs `X != Y`)
  is out of reach, and there is no description-length test, so one
  mislabelled example warps a rule. Recursive literals are kept to
  bound variables; Quinlan's argument ordering is not implemented.
- **Candidates for synthesis.** `synthesis.py` enumerates every rule up
  to a size, which stops being practical at three body atoms and two
  extra variables (562 candidates for one binary target). Mode
  declarations or metarules would bound the space by meaning instead of
  by size. Candidates must be positive: with negation the why-not
  constraint is unsound.
- **Why-not by evaluation.** A why-not clause costs a run of the engine
  per batch of candidates tried (219 runs for five rounds on the
  lesson's example), each from scratch. Maintaining one evaluation as
  rules are switched on would avoid most of that work; `incremental.py`
  maintains under a change of facts, not of rules.
- **Divide and query.** `diagnose.py` asks the oracle top-down, one
  question per step of the chain. Shapiro's halving needs the weight of
  each subtree; `--explain`'s tree already has it.
- **Mutation testing on one database.** `mutation.py` runs every mutant
  against the facts in the program file. A guard that those facts never
  exercise survives, and the fix is a second database, which the tool
  has no way to take. It has no mutant that swaps one predicate for
  another of the same arity, a realistic mistake.

## Smaller threads

- **Probabilistic inference beyond enumeration.** Exact probabilities
  come from enumerating every possible world
  (`exercises/09-exact-prob.py`). There is no knowledge compilation and
  no sampling ([lesson 9](lessons/09-probabilistic.md)).

## New terrain

Where modern Datalog engines have gone that the course has not. The
first would remove a limitation the course already admits.

- **Datalog with lattices** (Flix, Ascent, Datafun). Recursion through
  monotone aggregates such as shortest path, or interval analysis over
  a lattice, which stratified aggregation ([lesson 13](lessons/13-aggregation.md))
  refuses. It is semirings ([lesson 8](lessons/08-semirings.md)) in the
  form program analysis uses.
- **Egglog: Datalog and e-graphs.** Datalog combined with equality
  saturation, for compiler optimisation and term rewriting. The most
  active new area.
- **Differential and streaming Datalog** (Differential Dataflow, DBSP,
  Feldera). Incremental maintenance with negation and aggregation, the
  item under "Negation, aggregation and constraints" above, done as
  dataflow over changes with weights.
- **Compiling Datalog** (Soufflé). Rules turned into specialised code
  instead of interpreted; a lesson could generate Python for each rule
  and measure the difference.
- **Neural and differentiable Datalog** (Scallop, DeepProbLog).
  Provenance semirings with gradients, next to lessons 8 and 9.
- **Warded Datalog±** (Vadalog). The decidable frontier of the
  existential rules that the chase ([lesson 22](lessons/22-knowledge-graphs.md))
  starts on.
- **Distributed and parallel evaluation** (BigDatalog, RecStep). Mostly
  engineering, so the least suited to this course.
