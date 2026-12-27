"""tiny-datalog — a Datalog engine whose core you can read in an afternoon.

The package has three tiers.  `tiny_datalog.core` is the language —
AST, parser, validation, stratification — and `tiny_datalog.datalog` is
the base engine built on it, the bottom-up evaluator.  The names below
are their public surface, re-exported here so that library use reads as

    from tiny_datalog import Engine, Program, parse

`tiny_datalog.engines` lists the pluggable engines, which all give the
same answers: semi-naive and naive (`datalog`), `magic` (goal-directed
rewriting), `tabling` (top-down with memoing), `slg` (SLG resolution,
held to stratified programs), `database.evaluate` (SQLite does the
joins) and `genericjoin` (joins one variable at a time).

Everything else is an extension built on the core, asking a different
question of a program: `semantics` (stable and well-founded models),
`slg` (the well-founded model top-down, by SLG resolution),
`semiring` (provenance-weighted evaluation), `incremental` (maintenance
under updates), `subsumption` (KL-ONE style classification),
`containment` (query containment), `defeasible` (rules with exceptions
and priorities), `chase` (existential rules and labelled nulls),
`prolog` (a Prolog reader for the same syntax), `foil` and `synthesis`
(learning rules from examples), `diagnose` and `mutation` (finding
the rule at fault, and testing the tests), and `database` (facts and
rules kept in a SQLite file).
Import those by name: `from tiny_datalog import semiring`.
"""

from tiny_datalog.datalog import (
    # AST
    Var, Const, Struct, Atom, Literal, Rule,
    # errors
    DatalogError, ParseError, SafetyError, StratificationError,
    # front end
    parse, validate, stratify, parse_goal, check_query_atom, lint,
    # evaluation
    Program, Engine, run_program, assume, violations,
    # answers and justification
    match_answers, explain, whynot, proof, Step, Premise,
    # formatting
    format_atom, format_fact,
)

__version__ = "0.12.0"

__all__ = [
    "Var", "Const", "Struct", "Atom", "Literal", "Rule",
    "DatalogError", "ParseError", "SafetyError", "StratificationError",
    "parse", "validate", "stratify", "parse_goal", "check_query_atom",
    "lint",
    "Program", "Engine", "run_program", "assume", "violations",
    "match_answers", "explain", "whynot", "proof", "Step", "Premise",
    "format_atom", "format_fact",
    "__version__",
]
