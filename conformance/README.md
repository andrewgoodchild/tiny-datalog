# External conformance

`tests/` checks this engine against answers its author worked out.
This directory checks it against answers *other engines* produced:
[datalog-conformance](https://pypi.org/project/datalog-conformance/),
a corpus of programs harvested from Soufflé, Nemo and Crepe with the
results those engines give.

```sh
pip install datalog-conformance==0.1.0   # Python 3.11+, not a dependency
python3 conformance/run.py
python3 conformance/run.py --shard 1/4   # or in parts, side by side
```

Almost every core case runs twice over. First datalog-conformance's own
runner compares our semi-naive answers with the source engine's. Then
the same program goes through naive evaluation, magic sets, tabling,
SLG, SQL and Generic Join, and each must agree. One external program
thus tests seven engines against each other as well as against the
outside world.

The exceptions are Soufflé's two large examples, LUBM and hmmer, 22
cases over 52,000 and 103,000 input facts. Joins in the first five
engines are nested loops on purpose, and would take hours. The SQL
engine ([lesson 28](../lessons/28-datalog-in-a-database.md)) and the
Generic Join one ([lesson 29](../lessons/29-making-it-fast.md)) have
indexes. Those two run them, against each other and against Soufflé's
answers.

Every defeasible theory goes through `tiny_datalog/defeasible.py`
([lesson 18](../lessons/18-defeasible.md)) under each policy the case
names. Its conclusions must also satisfy the relations the proof
theory guarantees: +Δ within +∂, −∂ within −Δ, and no literal both
proved and refuted. CI runs it all on every push, in four parts: 217 cases pass,
111 core and 106 defeasible.

## What it does not run, and why

| Cases | Reason |
|---|---|
| 22 lifted from LUBM and hmmer | 10⁵ facts in a defeasible theory. The engines with indexes run Datalog, not those. |
| 4 using `+` or `-` | Arithmetic is the course's deliberate omission ([lesson 14](../lessons/14-arithmetic.md)). |
| 34 strict theories lifted from programs with `not` | Defeasible logic has strong negation (`~`) only, no negation as failure. |
| 7 with declared conflicts | SPINdle lets unrelated literals conflict. In defeasible logic only `p` and `~p` do. |
| 6 checked against DePYsible | DePYsible implements DeLP, which ranks arguments by *specificity*. Defeasible logic infers no priority; you state each one. |
| 2 from Antoniou's ambiguity example | The corpus labels an ambiguous literal `undecided`. The 2001 proof theory proves it −∂, checked clause by clause. |
| 3 on rational and lexicographic closure | A different family of nonmonotonic logics. |

Each skip is a capability the course chose not to have, or a case
written for a different logic, never a bug. `run.py` names each one
with its reason, and anything else that fails, fails the run.

## Translation

The corpus spells Datalog the Soufflé way: any bare name inside an
argument list is a variable, and predicates may be capitalised.
`adapter.py` translates token by token. It also does one rewrite that
goes beyond spelling. Nemo reads a variable that appears only under
`not` as "there is none", and this engine refuses that rule (lessons 3
and 17). For cases harvested from Nemo or Soufflé, the adapter applies
the fix lesson 17 teaches, projecting first. The corpus's own case that
expects the rule to be *refused* is left to the engine's native safety
check, which refuses it.
