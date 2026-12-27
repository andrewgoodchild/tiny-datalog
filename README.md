# tiny-datalog

[![tests](https://github.com/andrewgoodchild/tiny-datalog/actions/workflows/ci.yml/badge.svg)](https://github.com/andrewgoodchild/tiny-datalog/actions/workflows/ci.yml)
[![PyPI](https://img.shields.io/pypi/v/tiny-datalog)](https://pypi.org/project/tiny-datalog/)

**A Datalog toolkit in plain Python: engines, a rule-checking workbench,
and Datalog inside SQLite, with a course that explains all of it.**

It began in August 2026 as a small engine and a set of lessons. It is
more than that now, and has four parts you can use apart from each other:

- **A library and command line** with no dependencies. Seven evaluation
  strategies that must agree on every answer, and explanations of why a
  fact holds or does not.
- **Tools for the rules themselves**: find a contradiction or a redundant
  rule, trace a wrong answer to the rule at fault, measure whether your
  checks would notice a mistake, learn rules from examples.
- **Rules kept in a database.** Rules, facts and answers live in a SQLite
  file, beside tables another application owns. Changes repair the
  answers, and can be refused if they break a constraint.
- **A course** of
  [31 lessons](https://github.com/andrewgoodchild/tiny-datalog/blob/main/lessons/getting-started.md),
  from a first fact to current research, with worked exercises and
  [proofs in Lean](https://github.com/andrewgoodchild/tiny-datalog/blob/main/proofs/README.md).

What has stayed tiny is the center. The language and its evaluator are
about 1,500 lines, and you can read them in an afternoon. Everything else
is a module you can take, or leave, one at a time.

## What is Datalog?

A query language from the early 1980s, with three properties:

- **Declarative.** You state what follows from what, never how to
  compute it.
- **Recursive.** Rules may refer to themselves, so "at any depth" is the
  native kind of question.
- **Terminating.** Every stratified program finishes, `not`, comparisons
  and aggregates included. That is a theorem, and it is
  [proved](https://github.com/andrewgoodchild/tiny-datalog/blob/main/proofs/Proofs/Strata.lean).
  (*Stratified* means that nothing depends on its own negation. The
  engine checks, and names the cycle if something does.)

Say you deploy 12 services, on 160 packages joined by 292 dependency
edges, and a security flaw lands on one package. Which services are
exposed? Write down facts, and rules for deriving more. `:-` means "if",
the comma means "and", and capitals are variables:

```prolog
% programs/supply-chain.dl
depends(pkg4, pkg13).  service(pkg4).  vulnerable(pkg21, cve_2026_0001).  % ...

uses(X, Y) :- depends(X, Y).                  % you use what you depend on
uses(X, Z) :- depends(X, Y), uses(Y, Z).      % ...and whatever that uses

exposed(S, C) :- service(S), uses(S, L), vulnerable(L, C).
```

```
$ python3 datalog.py -q 'exposed(S, C)' programs/supply-chain.dl
?- exposed(S, C)
   exposed(pkg0, cve_2026_0001).
   exposed(pkg4, cve_2026_0001).
   exposed(pkg5, cve_2026_0001).
   exposed(pkg8, cve_2026_0001).
   (4 answers)
```

Ask why, and you get the derivation the answer came out of:

```
$ python3 datalog.py --explain 'exposed(pkg4, cve_2026_0001)' programs/supply-chain.dl
?- explain exposed(pkg4, cve_2026_0001)
   exposed(pkg4, cve_2026_0001)   [via exposed(S, C) :- service(S), uses(S, L), vulnerable(L, C).]
     service(pkg4)   (base fact)
     uses(pkg4, pkg21)   [via uses(X, Z) :- depends(X, Y), uses(Y, Z).]
       depends(pkg4, pkg13)   (base fact)
       uses(pkg13, pkg21)   [via uses(X, Y) :- depends(X, Y).]
         depends(pkg13, pkg21)   (base fact)
     vulnerable(pkg21, cve_2026_0001)   (base fact)
```

## Using it

```sh
pip install tiny-datalog
tiny-datalog -q 'exposed(S, C)' supply-chain.dl
```

```python
from tiny_datalog import run_program, explain

engine = run_program(open("supply-chain.dl").read())
for answer in engine.query("exposed(S, C)"):
    print(answer)                     # {'S': 'pkg0', 'C': 'cve_2026_0001'}
print("\n".join(explain(engine, "exposed", ("pkg0", "cve_2026_0001"))))
```

Facts can come from Python data, and a rule with no head is a constraint,
something that must never hold:

```python
rules = """
uses(X, Y) :- depends(X, Y).
uses(X, Z) :- depends(X, Y), uses(Y, Z).
exposed(S, C) :- service(S), uses(S, L), vulnerable(L, C).
:- exposed(S, C).
"""
engine = run_program(rules, facts={
    "depends": [("app", "lib"), ("lib", "core")],
    "service": ["app"],                         # one-column rows may be bare
    "vulnerable": [("core", "cve_2026_0001")],
})
engine.violations()     # [(constraint, [{'S': 'app', 'C': 'cve_2026_0001'}])]
```

`proof` gives an explanation as data instead of text. On the command
line, a violated constraint is exit status 3.

To leave the data where it is, put the rules in the database:

```python
from tiny_datalog.database import Database, Refused

with Database("shop.db", rules) as db:
    db.use_table("depends", "dependencies", ["package", "needs"])
    db.use_table("service", "services", ["name"])
    db.enforce()                        # refuse changes that break a rule
    try:
        db.add({"vulnerable": [("core", "cve_2026_0001")]})
    except Refused as exc:
        print(exc.violations)           # and nothing was changed
    db.query("uses(app, X)")
```

SQLite does the joins. When a row changes, whoever changed it, the next
question repairs the answers that depend on it.
([Lesson 28](https://github.com/andrewgoodchild/tiny-datalog/blob/main/lessons/28-datalog-in-a-database.md)
and [lesson 30](https://github.com/andrewgoodchild/tiny-datalog/blob/main/lessons/30-keeping-it-right.md).)

The other tools install as `tiny-datalog-database`, `-diagnose`,
`-mutation`, `-containment`, `-semiring` and so on.
[The map of the code](https://github.com/andrewgoodchild/tiny-datalog/blob/main/tiny_datalog/README.md)
lists every module. For coding agents, `skills/tiny-datalog/SKILL.md`
teaches the language and the habits; copy it to your agent's skills
directory.

## Why rules, and not a program?

Rules that encode a policy tend to outlive the query that prompted them.
They are reviewed, inherited and changed under pressure, and sooner or
later somebody asks why a decision came out as it did, or whether the
rules make sense at all. Those are questions about the rules, not about a
run, and Datalog can answer them because of what it gave up:

| Question about the rules | Datalog | A general-purpose program |
|---|---|---|
| Does it terminate? | yes, by construction | undecidable |
| Are the rules circular? | decidable, and it names the cycle | n/a, recursion is ordinary |
| Is there exactly one consistent answer? | decidable | not even well-formed |
| Is one rule redundant given another? | decidable without recursion | undecidable |

That matters more now that a language model may have written the rules.
`eligible(P) :- member(P, H), qualifying_household(H), not employed(P).`
can be reviewed by someone who does not program.

Two limits. An engine checks coherence, not intent: rules can pass every
check and still be the wrong policy. And for a one-off question, or
anything heavy on arithmetic, forty lines of ordinary code is the better
tool.

## The course

```sh
git clone https://github.com/andrewgoodchild/tiny-datalog && cd tiny-datalog
python3 tests.py        # 644 tests; -j 4 runs 4 at a time
```

The lessons, exercises and example programs come with the repository, not
the package.
[Getting started](https://github.com/andrewgoodchild/tiny-datalog/blob/main/lessons/getting-started.md)
has the full list, reading paths by purpose, and a table of questions with
the command that answers each. Lessons 1–5 are the spine. After that, go
where you like: provenance and probability, tabling, authorization,
program analysis, knowledge graphs, time, memory for an agent, learning
rules, databases. There is a
[glossary](https://github.com/andrewgoodchild/tiny-datalog/blob/main/lessons/glossary.md)
and a list of [every work cited](https://github.com/andrewgoodchild/tiny-datalog/blob/main/lessons/references.md).

## Claims you can check

- **The lessons are run.** Every command quoted in a lesson is executed
  in CI and its output compared.
- **The engines check each other.** A fuzzer generates random programs,
  and all seven strategies must give the same answers and the same
  counterexamples. Incremental repairs are held to evaluating from
  nothing, after every random change.
- **Other people's engines check them too.**
  [`conformance/`](https://github.com/andrewgoodchild/tiny-datalog/tree/main/conformance)
  runs 217 cases harvested from Soufflé, Nemo, Crepe and SPINdle. Every
  skipped case is named, with the reason.
- **The tests are tested.** `benchmarks/mutate.py` breaks the code one
  line at a time. At 0.7.0 the suite caught 91% of 3,322 breaks.
- **Timings can be reproduced**, the unflattering ones included. Asking
  about one node near the end of a chain of 150, magic sets derives 66
  facts instead of 11,175. Asking about the first, it takes 2.19 s
  instead of 0.62
  ([lesson 7](https://github.com/andrewgoodchild/tiny-datalog/blob/main/lessons/07-magic-sets.md) says why).

### The theorems are proved in Lean

Tests show that an answer is right on the programs you tried. Some claims
here are about every program there could be, and those are proved, in
[Lean 4](https://lean-lang.org), which checks each step and rejects a
proof with a gap. A hundred short theorems cover 28 of the lessons: every
stratified program finishes; every way of stratifying one gives the same
answers; semi-naive evaluation and magic sets lose nothing; a repaired
answer is the one evaluating again would give. They use no library, and
`cd proofs && lake build --wfail` checks them in seconds.

The proofs are about the algorithms, not the Python that carries them
out. What the Python answers is checked by a program that is itself proved
right in Lean: if it accepts an engine's answers, none is wrong and none is
missing. `python3 proofs/check.py program.dl` asks it about all seven
engines, and CI does so for programs from the lessons and for random
ones. It covers `not`, comparisons, stratified aggregates and integrity
constraints.
[proofs/](https://github.com/andrewgoodchild/tiny-datalog/blob/main/proofs/README.md)
says what is proved for each lesson, what each proof assumes, and what is
left out.

## What this is not

Not an engine for a large workload. Most of the strategies join by nested
loop, so that the algorithms stay readable; the fast ones are `--engine
sql`, which hands its joins to SQLite, and `--engine generic`. For real
volume see Soufflé, RDFox or Feldera, for hard search problems clingo, and
for Datalog over a dozen SQL dialects
[pyDatalog](https://pypi.org/project/pyDatalog/).

Two things are missing on purpose:

- **Arithmetic.** `Z = X + 1` makes values nobody stated, and termination
  goes with it.
  [Lesson 14](https://github.com/andrewgoodchild/tiny-datalog/blob/main/lessons/14-arithmetic.md)
  is the whole story, including what to do instead.
- **A REPL (interactive prompt).** Run a file, or call it from Python.

[BACKLOG.md](https://github.com/andrewgoodchild/tiny-datalog/blob/main/BACKLOG.md)
has what is missing for want of time.
