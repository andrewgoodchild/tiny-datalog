# Getting started

Everything is standard-library Python — there is nothing to install
beyond Python 3.9+.

```sh
git clone https://github.com/andrewgoodchild/tiny-datalog
cd tiny-datalog
python3 tests.py                     # 635 tests, should all pass
python3 datalog.py programs/reachability.dl
```

### Where the code lives

Everything lives in `tiny_datalog/`, in three tiers:

- **the core**, `core.py`: the language itself — the AST, the parser,
  the safety check, stratification, matching and formatting. Every
  other module imports it, and it imports none of them.
- **the engines**: seven interchangeable ways to evaluate a stratified
  program, which must all give the same answers — semi-naive and naive
  (`datalog.py`, the base engine, which also holds `--explain` and the
  command line), magic sets (`magic.py`), tabling (`tabling.py`), SLG
  resolution (`slg.py`, which is also an extension), SQL run by
  SQLite (`database/evaluate.py`) and Generic Join (`genericjoin.py`).
  `engines.py` lists them and states
  the interface they share.
- **the extensions**: modules that ask a program a different question —
  `semantics.py`, `slg.py`, `semiring.py`, `incremental.py`, `prolog.py`,
  `subsumption.py`, `containment.py`, `defeasible.py`, `chase.py`,
  four that work on the rules themselves (`foil.py` and `synthesis.py`
  find them, `diagnose.py` and `mutation.py` check them), and
  `database/`, which keeps facts and rules in a SQLite file.

[The map of the code](../tiny_datalog/README.md) has a line on every
module.

The `.py` files at the repo root are three-line launchers so that every
command in these lessons runs straight from a checkout. When a lesson
says to read `semiring.py`, it means `tiny_datalog/semiring.py`.

If you want the engine in a project of your own rather than a course to
read, install it instead — the lessons are not needed:

```sh
pip install tiny-datalog
tiny-datalog -q 'ancestor(abe, X)' family.dl
```

## Running programs

A program is a plain-text `.dl` file of facts and rules:

```prolog
% comments start with % (or #)
parent(abe, bob).                        % a fact
ancestor(X, Y) :- parent(X, Y).          % a rule
ancestor(X, Z) :- parent(X, Y), ancestor(Y, Z).
```

Save that as `family.dl` and run it:

```sh
python3 datalog.py family.dl
```

The engine prints every *derived* relation (add `--all` to also print the
input facts). The other modes:

| Command | What it does |
|---|---|
| `python3 datalog.py prog.dl` | evaluate, print derived relations |
| `python3 datalog.py -q 'ancestor(abe, X)' prog.dl` | evaluate, answer a query |
| `python3 datalog.py --magic -q '...' prog.dl` | answer the query *goal-directedly* (magic sets) |
| `python3 datalog.py --trace prog.dl` | show strata and per-round derivation counts |
| `python3 datalog.py --models prog.dl` | stable models + well-founded model; `--trace` shows the search, `-q` picks the atoms printed |
| `python3 datalog.py --naive --trace prog.dl` | naive evaluation with per-round derivation counts |
| `python3 datalog.py --explain 'path(a, d)' prog.dl` | print a derivation tree — *why* is this fact true? |
| `python3 datalog.py --assume 'edge(a, z).' prog.dl` | what if? evaluate as though facts were added (or, with `fact~.`, removed) |
| `python3 datalog.py --engine tabling -q '...' prog.dl` | answer with any of the seven engines: `seminaive` (the default), `naive`, `magic`, `tabling`, `slg`, `sql`, `generic` |
| `python3 tabling.py prog.dl -q 'goal(X)' -t` | tabled top-down evaluation (handles left recursion) |
| `python3 slg.py prog.dl -q 'goal(X)' -t` | SLG resolution: tabling with negation through recursion, undefined answers named |
| `python3 incremental.py prog.dl -u 'f(a)~. f(b).'` | apply retractions/insertions to a live materialisation (`--strategy bf` checks before deleting) |
| `python3 semiring.py --semiring minplus prog.dl` | evaluate over a semiring (costs, counts, provenance, probabilities) |
| `python3 incremental.py` | demo: repair derived facts on insert/delete instead of recomputing |
| `python3 prolog.py prog.pl -q 'goal(X)'` | top-down Horn clauses *with* function symbols |
| `python3 subsumption.py ontology.dl` | classify a KL-ONE-style ontology (compiled to Datalog) |
| `python3 containment.py prog.dl` | minimise conjunctive queries; `--contains` tests containment |
| `python3 defeasible.py theory.dfl` | defeasible logic: strict `->`, defeasible `=>`, defeaters `~>`, priorities `r1 > r2` |
| `python3 chase.py prog.dl` | existential rules: head variables the body does not bind are invented as labelled nulls |
| `python3 foil.py facts.dl --examples file` | learn rules for one predicate from examples, a literal at a time (FOIL) |
| `python3 synthesis.py facts.dl --examples file` | learn rules by choosing among candidates, guided by provenance; `--candidates` takes them from a file |
| `python3 diagnose.py prog.dl --expect file` | trace wrong and missing answers to the rule at fault; also `--against ref.dl`, `--wrong`, `--missing`, `--ask` |
| `python3 mutation.py prog.dl --expect file` | mutation-test the rules: which mistakes would the constraints and expectations notice? |
| `python3 database.py prog.dl --db file --table 'p=t(a, b)'` | evaluate over tables in a SQLite file, and keep rules and answers there; `--sql p` prints one query for a predicate, `--work` the rows each join goes through |

## Syntax reference

- **Constants**: lowercase identifiers (`bob`), integers (`42`), quoted
  strings (`"Mary Jane"`).
- **Variables**: start with an uppercase letter (`X`, `Cook`); `_` is an
  anonymous variable.
- **Facts** end with `.` and must be ground (no variables).
- **Rules**: `head :- literal, literal, ... .` Every literal is an atom,
  `not atom`, or a comparison (`X < Y`, with `<`, `<=`, `>`, `>=`, `=`,
  `!=`). `not` is the negation keyword (and is reserved).
- **Constraints**: `:- literal, ... .` — a rule with no head, whose body
  must never hold. Each match is reported as a counterexample, and the
  exit status is 3.
- **Safety**: every variable in a rule's head, under `not`, or in a
  comparison must also appear in a positive body literal.
- Zero-arity atoms are fine: `rainy.` and `wet :- rainy.`
- **Warnings** on stderr flag legal mistakes: a predicate nothing
  defines (with the nearest name), a missing base case, and
  comparisons that contradict each other.
- **Examples and expectations** are separate files in the same
  syntax, read by the four tools of lessons 25–27: a fact must be
  derived, and `:- fact.` must not be.
  Each program in `programs/` has one beside it (`family.dl`,
  `family.expect`), which is a quick way to see what it is for.

## Using it from Python

```python
from tiny_datalog import run_program, parse
from tiny_datalog.magic import magic_query

engine = run_program(open("family.dl").read())
print(engine.rels["ancestor"])           # set of tuples
print(engine.query("ancestor(bob, X)"))  # [{'X': ...}, ...], one dict per answer

# facts from Python data instead of text: {predicate: rows}
engine = run_program(open("family.dl").read(),
                     facts={"parent": [("dan", "eve")]})

query = parse("ancestor(bob, X).")[0].head
_, answers = magic_query(parse(open("family.dl").read()), query)

# any engine, by name, behind one interface: answers() is a set of tuples
from tiny_datalog.engines import ENGINES
tabled = ENGINES["tabling"](parse(open("family.dl").read()))
print(tabled.answers(query))
```

`tiny_datalog` re-exports the public names of the core and the base
engine — the AST classes, `parse`, `validate`, `stratify`, `Program`,
`Engine`, `run_program`, `explain`, `whynot` and the error types — so
`from tiny_datalog import Engine, parse` works whichever of the two
files a name lives in, as does the older `from tiny_datalog.datalog
import parse`. The other engines and the extensions keep their own
modules: `from tiny_datalog import semiring, tabling, slg, incremental`.

## Where to go next

## What it can answer

Every row runs against the shipped programs — no dependencies, no
install step, Python 3.9+. A question, the command that answers it,
and the lesson that builds the machinery:

| Question | Command | Lesson |
|---|---|---|
| What follows from these facts and rules? | `python3 datalog.py programs/family.dl` | [1](01-first-steps.md) |
| What's reachable, at any depth? | `python3 datalog.py --trace programs/reachability.dl` | [2](02-recursion.md) |
| What holds *unless* something else does? | `python3 datalog.py programs/tweety.dl` | [3](03-negation.md) |
| Answer just this query — don't compute everything | `python3 datalog.py --magic -q 'path(n5, X)' programs/reachability.dl` | [7](07-magic-sets.md) |
| Is this rule set self-contradictory? | `python3 datalog.py --models programs/eligibility-paradox.dl` | [5](05-beyond-stratification.md) |
| What are all the ways to satisfy these rules? | `python3 datalog.py --models -q 'painted(R, C)' programs/colouring.dl` | [5](05-beyond-stratification.md) |
| Why did you conclude that? | `python3 datalog.py --explain 'eligible(bob)' programs/eligibility.dl` | [1](01-first-steps.md), [2](02-recursion.md) |
| Which facts does the conclusion rest on? | `python3 semiring.py -s why programs/routes.dl` | [8](08-semirings.md) |
| What's the cheapest route? How many ways? | `python3 semiring.py -s minplus programs/routes.dl` | [8](08-semirings.md) |
| How likely is it? | `python3 semiring.py -s viterbi programs/prob-reach.dl` | [9](09-probabilistic.md) |
| The data changed — what changed in the answers? | `python3 incremental.py programs/dred-graph.dl -u 'edge(n3, n4)~.'` | [10](10-incremental.md) |
| How many, how much, largest? | `python3 datalog.py programs/spending.dl` | [13](13-aggregation.md) |
| Answer a goal top-down, even left-recursive | `python3 tabling.py programs/left-recursive.dl -q 'ancestor(abe, X)'` | [15](15-tabling.md) |
| Ask an unstratified program top-down, and see why an answer is undefined | `python3 slg.py programs/win.dl -q 'win(X)'` | [15](15-tabling.md) |
| Change a fact, and rebuild only the tables a later query reads | `python3 slg.py programs/reachability.dl --lazy -q 'path(n1, X)' -u 'edge(n8, n9).' -q 'path(n8, X)'` | [15](15-tabling.md) |
| Change a fact and re-ask, rebuilding only the tables it touches | `python3 slg.py programs/reachability.dl -q 'path(n1, X)' -u 'edge(n3, n4)~.' -q 'path(n1, X)'` | [15](15-tabling.md) |
| Recurse through `min` — the earliest you can reach each city | `python3 slg.py programs/earliest.dl -q 'arrive(X, T)'` | [15](15-tabling.md) |
| Recurse through `max` with a case split — the widest path | `python3 tabling.py programs/widest.dl -q 'wide(X, B)'` | [15](15-tabling.md) |
| See how a tabled engine derived each answer, read off its tables | `python3 tabling.py programs/earliest.dl -e 'arrive(rome, T)'` | [15](15-tabling.md) |
| Search a finite space — where can eight queens go? | `python3 tabling.py programs/queens.dl -q 'queens8(r0, X1, X2, X3, X4, X5, X6, X7)'` | [15](15-tabling.md) |
| What if I allow function symbols, and lose termination? | `python3 prolog.py programs/peano.pl -q 'add(X, Y, s(s(zero)))'` | [11](11-horn-clauses.md) |
| What do these definitions entail about each other? | `python3 subsumption.py programs/family-ontology.dl` | [12](12-kl-one-subsumption.md) |
| Are these two queries the same query? | `python3 containment.py programs/minimise.dl` | [16](16-containment.md) |
| Does absence mean false, or just unrecorded? | `python3 datalog.py programs/missing-data.dl` | [4](04-closed-and-open-worlds.md) |
| Can it do arithmetic? | `python3 datalog.py -q 'plus(X, Y, n4)' programs/bounded-arithmetic.dl` | [14](14-arithmetic.md) |
| Can it say "for all"? | `python3 datalog.py -q 'sub(rich, stream)' programs/record-subtyping.dl` | [6](06-for-all.md) |
| Why did you *not* conclude that? | `python3 datalog.py --explain 'may_borrow(kim)' programs/lending.dl` | [17](17-writing-rules.md) |
| How do I write rules someone else can sign off? | `python3 datalog.py --explain 'may_borrow(iris)' programs/lending.dl` | [17](17-writing-rules.md) |
| Do the rules break the policy, stated another way? | `python3 datalog.py programs/lending-draft2-checked.dl` | [17](17-writing-rules.md) |
| What holds when rules have exceptions, and exceptions to those? | `python3 defeasible.py programs/birds.dfl` | [18](18-defeasible.md) |
| Which conflicts did the policy forget to rank? | `python3 defeasible.py -q 'may_borrow(P)' programs/lending-defeasible-draft.dfl` | [18](18-defeasible.md) |
| Who can see this document, and through which group? | `python3 datalog.py --explain 'can(bob, view, roadmap)' programs/access.dl` | [20](20-authorization.md) |
| Which method does this call actually reach? | `python3 datalog.py -q 'calls(S, M)' programs/callgraph.dl` | [21](21-program-analysis.md) |
| Can user input reach a database query? | `python3 datalog.py --explain 'finding(sink1, t)' programs/taint.dl` | [21](21-program-analysis.md) |
| What does a knowledge graph's schema imply about its data? | `python3 datalog.py -q 'clash(X, C, D)' programs/kg.dl` | [22](22-knowledge-graphs.md) |
| What must exist, though nobody recorded it? | `python3 chase.py -q 'works_in(alice, D)' programs/org-chart.dl` | [22](22-knowledge-graphs.md) |
| What was true on a given date? Who overlapped with whom? | `python3 datalog.py -q 'colleagues(X, Y, C)' programs/employment.dl` | [23](23-time.md) |
| What did we know then, as against now? | `python3 datalog.py -q 'holds_at(bob, works_at, C, "2021-09-30", K)' programs/employment-bitemporal.dl` | [23](23-time.md) |
| What does the assistant remember, and from which conversation? | `python3 datalog.py --explain 'reports_to(user, marco)' programs/memory.dl` | [24](24-memory.md) |
| What rule would explain these examples? | `python3 foil.py programs/kinship.dl --examples programs/ancestor.examples` | [25](25-finding-rules.md) |
| ...from only a dozen examples, recursion included? | `python3 synthesis.py programs/kinship.dl --examples programs/ancestor-sparse.examples` | [26](26-synthesis.md) |
| Which of these candidate rules fit the evidence? | `python3 synthesis.py programs/kinship.dl --examples programs/sg.examples --candidates programs/sg.candidates` | [26](26-synthesis.md) |
| This answer is wrong. Which rule is at fault? | `python3 diagnose.py programs/lending-draft2.dl --wrong 'may_borrow(kim)'` | [27](27-validating-rules.md) |
| I changed a rule. What changed, and which line did it? | `python3 diagnose.py programs/access-draft.dl --against programs/access.dl` | [27](27-validating-rules.md) |
| Would my tests notice if a rule were wrong? | `python3 mutation.py programs/access.dl --expect programs/access.expect` | [27](27-validating-rules.md) |
| My data is in a database. Can the rules go to it? | `python3 database.py programs/packages.dl --load programs/packages.sql --table 'depends=dependencies(package, needs)' --table 'runs=services(name, package)' --table 'advisory=advisories(id, package, severity)'` | [28](28-datalog-in-a-database.md) |
| What SQL would this predicate be? | `python3 database.py programs/even-odd.dl --sql even` | [28](28-datalog-in-a-database.md) |
| Why is this rule slow? | `python3 database.py programs/triangles.dl --work` | [29](29-making-it-fast.md) |
| Can the database refuse a change that breaks a rule? | `python3 database.py exercises/30-answers.dl --enforce -u 'depends(tls, shop).'` | [30](30-keeping-it-right.md) |

Provenance, in full:

```
$ python3 semiring.py -s why -q 'path(a, d)' programs/routes.dl
Semiring: why   (fixpoint after 5 rounds)
?- path(a, d)
   path(a, d) = {edge(a, b), edge(b, c), edge(c, d)} | {edge(a, b), edge(b, d)} | {edge(a, c), edge(c, d)}
   (1 answer)
```

Three independent derivations, each a minimal set of base facts. Remove
one fact from a witness and that witness fails; remove all three and the
conclusion goes away. That is an audit trail computed rather than
narrated.

The lessons are numbered in reading order. Lessons 1–5 are the spine
and everything after assumes them: facts and rules, recursion,
negation, what negation *assumes* (closed vs open worlds), and what an
unstratifiable program *means* (stable models). After the spine there
is no single mandatory sequence — the paths below say what to read for
a given purpose.

| If you are here to... | Read |
|---|---|
| write rules for a real policy | 13 (aggregation), 4 (missing data), 6 (for-all), 17 (authoring) |
| understand how evaluation works | 2, 7 (magic sets), 15 (tabling), and the *Under the hood* sections |
| know what a rule set *means* | 5 (stable models), 4 (open vs closed worlds) |
| get at the theory | 8 (semirings), 11 (Horn clauses), 16 (containment), 19 (the neighbours) |
| see it proved, not only argued | the *Proving it* paragraph near the end of most lessons, and [proofs/](../proofs/README.md) |
| see where it meets machine learning | 8, 9 (probabilistic) |
| keep answers fresh as data changes | 10 (incremental), 28, then 30 (in a database) |
| run rules over data in a database | 2, 4, then 28 (Datalog in a database) |
| make slow rules fast | 2, 7, 28, then 29 (joins) |
| have a database refuse what breaks a rule | 3, 17, 28, then 30 (constraints at commit) |
| reason about definitions, not data | 12 (subsumption) |
| decide who may do what | 4, 17, then 20 (authorization) |
| analyse code | 2, 3, 7, then 21 (program analysis) |
| reason over a knowledge graph | 4, 12, then 22 (knowledge graphs and the chase) |
| reason about time and history | 3, 13, 14, then 23 (time) |
| give an agent a memory it can explain | 8, 17, 23, then 24 (memory) |
| learn rules from examples | 4, 8, 16, then 25 (FOIL) and 26 (synthesis) |
| check rules you did not write, or a model did | 16, 17, then 27 (validating), with 26 for where candidates come from |

**The full list:**

0. [What is Datalog, and why should you care?](00-what-is-datalog.md)
1. [Facts, rules, and queries](01-first-steps.md)
2. [Recursion and semi-naive evaluation](02-recursion.md)
3. [Negation and stratification](03-negation.md)
4. [Closed and open worlds, and what null means](04-closed-and-open-worlds.md)
5. [Beyond stratification: stable models](05-beyond-stratification.md)
6. [For all, in a language that only has there-exists](06-for-all.md)
7. [Magic sets: asking questions efficiently](07-magic-sets.md)
8. [Semirings: provenance and recursive aggregation](08-semirings.md)
9. [Probabilistic Datalog, honestly](09-probabilistic.md)
10. [Incremental maintenance](10-incremental.md)
11. [Horn clauses: the boundary Datalog lives on](11-horn-clauses.md)
12. [KL-ONE and subsumption](12-kl-one-subsumption.md)
13. [Aggregation, and the lattices beyond it](13-aggregation.md)
14. [Arithmetic: the price of numbers](14-arithmetic.md)
15. [Tabling: top-down without the cliff](15-tabling.md)
16. [Containment: the same search, one level up](16-containment.md)
17. [Writing rules that survive review](17-writing-rules.md)
18. [Rules with exceptions: defeasible logic](18-defeasible.md)
19. [The neighbours: SQL, F-logic, Haskell, category theory](19-neighbours.md)
20. [Authorization: who may do what, and the proof](20-authorization.md)
21. [Program analysis: when the database is a program](21-program-analysis.md)
22. [Knowledge graphs: ontologies over data, and the chase](22-knowledge-graphs.md)
23. [Time: facts that stop being true](23-time.md)
24. [Memory: the model writes the facts, the rules decide](24-memory.md)
25. [Finding rules: FOIL, and what greed costs](25-finding-rules.md)
26. [Finding rules by selection: provenance tells the search why](26-synthesis.md)
27. [Validating rules: which rule is wrong, and would anyone notice](27-validating-rules.md)
28. [Datalog in a database: take the rules to the data](28-datalog-in-a-database.md)
29. [Making it fast: count what a join goes through](29-making-it-fast.md)
30. [Keeping it right: repair the answers, refuse the change](30-keeping-it-right.md)

Five groupings worth knowing about, because each is a single idea told
across several lessons: **3, 6 and 13** share one thesis (finish a
relation before you negate or summarise it); **7 and 15** are one
argument about top-down evaluation; **4 and 12** are one contrast
met twice — 4 shows closed against open worlds from the data side,
and 12 builds the reasoner living on the other side of it; and
**4, 20 and 22** keep asking lesson 4's question — what an empty
revocation list means (20), and what a fact nobody recorded means in a
knowledge graph (22); and **25, 26 and 27** are one arc run backwards,
from the facts that should hold to rules that derive them, and then
to whether those rules deserve trust.

Hit a word you don't know? [glossary.md](glossary.md) defines every
technical term the course uses, with the lesson that introduces it.
Chasing a claim to its source? [references.md](references.md) lists
every work the lessons cite, by lesson.
