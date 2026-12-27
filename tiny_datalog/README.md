# The map of the code

Pure standard-library Python. Read `core.py` and the first half of
`datalog.py` and you have read a complete Datalog: parse, check, stratify,
evaluate. That is about 1,500 lines. Every other module is built on those
two and can be read by itself. A test holds each to 500 lines (`slg.py`,
which is tabling plus a scheduler, has 700).

The lesson that introduces a module ends with an *Under the hood* section
on how to read it.

```
core.py         the language every module shares: AST, parser, safety
                checks, comparisons, stratification, matching,
                formatting, query helpers, warnings

 engines: seven strategies, one answer (engines.py lists them)
  datalog.py    the base engine: semi-naive and naive bottom-up
                evaluation, aggregation, integrity constraints,
                --explain / why-not, --assume, the CLI
  magic.py      the magic-sets rewriting (a program-to-program pass)
  tabling.py    tabled top-down evaluation (iterative QSQR), and the
                front end both tabled engines share
  tablespace.py the table space both tabled engines keep through
                updates: incremental tabling, eager or lazy, and
                explanations read off the tables
  lattice.py    answer subsumption: recursion through min and max,
                for both tabled engines
  genericjoin.py  Generic Join: one variable at a time, over tries
  engines.py    the registry and the interface the seven share (the
                fifth is SLG, from slg.py below, held to stratified
                programs; the sixth is SQL, from database/)

 extensions: other questions asked of the same programs
  semantics.py  grounding, stable models (a SAT solver proposes, the
                definition checks), the well-founded model
  sat.py        the forty-line SAT solver that semantics.py and
                synthesis.py share
  slg.py        SLG resolution: the well-founded model, top-down
  semiring.py   semiring-valued evaluation (costs, counts, provenance,
                probabilities)
  incremental.py  insertions + DRed deletions over a live materialisation
  prolog.py     top-down SLD resolution with function symbols
  subsumption.py  KL-ONE-style EL classifier, compiled to Datalog
  containment.py  query containment and minimisation by homomorphism
  defeasible.py   defeasible logic: exceptions, priorities, defeaters
  chase.py      existential rules: the chase, labelled nulls, weak
                acyclicity
  foil.py       learning rules from examples: FOIL
  synthesis.py  learning rules by selection: a SAT solver, steered by
                why and why-not provenance
  diagnose.py   algorithmic debugging: from a wrong or missing answer
                to the rule at fault
  mutation.py   mutation testing for rules, with equivalent mutants
                proved by containment

 database/: Datalog in a SQLite file
  plan.py       a rule body as a query plan, and the plan as SQL
  evaluate.py   semi-naive evaluation with SQLite doing the joins
                (the sixth engine)
  repair.py     stored answers put right after a change, and the
                constraints the change breaks
  indexes.py    the fewest indexes that serve every lookup
  work.py       how many rows each join went through
  view.py       a predicate as one recursive query, for CREATE VIEW
  store.py      Database: rules, facts and answers kept beside the data
  questions.py  the half of Database that reads
  sources.py    predicates read from tables of yours
  why.py        proofs read out of the database
  cli.py        the command line
```

## The rest of the repository

```
*.py            three-line launchers, so `python3 datalog.py ...` works
                straight from a checkout with nothing installed
programs/       teaching programs, named for what they model
lessons/        getting started, glossary, and lessons 0–30
exercises/      worked answers, run by the tests
proofs/         the lessons' theorems, proved in Lean 4, and a checker
                for the engines' answers built on them (nothing else
                needs it)
cases/          golden test cases; add one without writing Python
skills/         an Agent Skill that teaches coding agents to use the engine
conformance/    the external datalog-conformance corpus, run against
                every evaluation strategy
benchmarks/     generate.py scales the inputs, repair.py prints lesson
                30's tables, and mutate.py breaks the code one line at a
                time to see what the tests notice
tests/          run by tests.py: every shipped program and exercise
                answer, every engine against the others, and a seeded
                fuzzer
```
