import Checker
import Lean.Data.Json
/-!
# `check`: reads claims, prints verdicts

One claim to a line of standard input, as JSON; one verdict to a line of
standard output.  `check.py` writes the claims.  A claim is

    {"rules": [[HEAD, [ATOM...], [ATOM...], [[OP, TERM, TERM]...]]...],
     "folds": [[PREDICATE, [TERM...], FUNCTION, VARIABLE, [TERM...],
                [ATOM...], [ATOM...], [[OP, TERM, TERM]...]]...],
     "constraints": [[[ATOM...], [ATOM...], [[OP, TERM, TERM]...],
                      [{VARIABLE: VALUE...}...]]...],
     "level": {PREDICATE: NUMBER...},
     "answers": [[PREDICATE, [VALUE...], RULE, {VARIABLE: VALUE...}]...]}

with the answers in the order of their proofs.  `folds` are the rules
with an aggregate, `FUNCTION(VARIABLE)`, between the other arguments of
the head; an answer that one gives has any number for its RULE.  A
constraint is a body and the counterexamples found.  An ATOM is [PREDICATE,
[TERM...]], a TERM is ["X"] for a variable or a VALUE, and a VALUE is a
string or {"n": NUMERATOR, "d": DENOMINATOR}.

Nothing here is proved.  It is the part to read if you want to know that
the question put to `accepts` is the one that was asked.
-/

open Lean Datalog Datalog.Checker

def value (j : Json) : Except String Value :=
  match j with
  | .str s => pure (.str s)
  | _ => do
    let n ← (← j.getObjVal? "n").getInt?
    let d ← (← j.getObjVal? "d").getNat?
    if d = 0 then throw "a denominator is 0"
    pure (.num (mkRat n d))

def term (j : Json) : Except String (Term Value) :=
  match j with
  | .arr #[.str x] => pure (.var x)
  | _ => .const <$> value j

def atom (j : Json) : Except String (Atom Value) := do
  let .arr #[.str p, .arr args] := j | throw s!"not an atom: {j.compress}"
  pure ⟨p, (← args.mapM term).toList⟩

def comparison (j : Json) : Except String (Op × Term Value × Term Value) := do
  let .arr #[.str op, a, b] := j | throw s!"not a comparison: {j.compress}"
  let a ← term a
  let b ← term b
  match op with
  | "<" => pure (.lt, a, b)
  | "<=" => pure (.le, a, b)
  | ">" => pure (.lt, b, a)
  | ">=" => pure (.le, b, a)
  | "=" => pure (.eq, a, b)
  | "!=" => pure (.ne, a, b)
  | _ => throw s!"unknown comparison {op}"

def body (pos neg compare : Array Json) : Except String Body := do
  pure { pos := (← pos.mapM atom).toList, neg := (← neg.mapM atom).toList,
         compare := (← compare.mapM comparison).toList }

def rule (j : Json) : Except String CRule := do
  let .arr #[head, .arr pos, .arr neg, .arr compare] := j
    | throw s!"not a rule: {j.compress}"
  pure { ← body pos neg compare with head := ← atom head }

def func : String → Except String Func
  | "count" => pure .count
  | "sum" => pure .sum
  | "min" => pure .min
  | "max" => pure .max
  | f => throw s!"unknown aggregate {f}"

def fold (j : Json) : Except String CFold := do
  let .arr #[.str pred, .arr before, .str f, .str over, .arr after,
      .arr pos, .arr neg, .arr compare] := j
    | throw s!"not a rule with an aggregate: {j.compress}"
  pure { ← body pos neg compare with
         pred, before := (← before.mapM term).toList, func := ← func f, over,
         after := (← after.mapM term).toList }

def values (vals : Std.TreeMap.Raw String Json compare) : Except String Values :=
  vals.toList.mapM fun (x, v) => do pure (x, ← value v)

def constraint (j : Json) : Except String (Body × List Values) := do
  let .arr #[.arr pos, .arr neg, .arr compare, .arr found] := j
    | throw s!"not a constraint: {j.compress}"
  pure (← body pos neg compare, (← found.mapM fun s => do values (← s.getObj?)).toList)

def answer (age : Nat) (j : Json) : Except String (Fact Value × Why) := do
  let .arr #[.str p, .arr args, k, .obj vals] := j | throw s!"not an answer: {j.compress}"
  pure ((p, (← args.mapM value).toList), { age, rule := ← k.getNat?, vals := ← values vals })

def claim (line : String) : Except String Claim := do
  let j ← Json.parse line
  let rules ← (← j.getObjVal? "rules").getArr?
  let folds ← (← j.getObjVal? "folds").getArr?
  let constraints ← (← j.getObjVal? "constraints").getArr?
  let level ← (← j.getObjVal? "level").getObj?
  let answers ← (← j.getObjVal? "answers").getArr?
  let mut levels := ∅
  for (p, n) in level.toList do
    levels := levels.insert p (← n.getNat?)
  let mut facts := ∅
  for h : i in [0:answers.size] do
    let (f, w) ← answer i answers[i]
    facts := facts.insert f w
  pure { rules := (← rules.mapM rule).toList, folds := (← folds.mapM fold).toList,
         level := levels, answers := facts,
         constraints := (← constraints.mapM constraint).toList }

def Value.show : Value → String
  | .num q => if q.den = 1 then toString q.num else s!"{q.num}/{q.den}"
  | .str s => s

def Fact.show (f : Fact Value) : String :=
  s!"{f.1}({", ".intercalate (f.2.map Value.show)})"

/-- What to say of a claim that is not consistent. -/
def complaint (c : Claim) : String :=
  let ix := c.index
  let rs := c.folded ix
  match c.unsupported rs with
  | some f => s!"no: nothing older gives {Fact.show f}"
  | none => match c.unfinished ix rs with
    | some (p, n) => s!"no: an answer is missing from {p}/{n}"
    | none => "no"

/-- `right` is `accepted_answers_are_right` and `counterexamples_are_right`,
    and `stable` is `consistent_stable`. -/
def verdict (c : Claim) : String :=
  if c.consistent then
    if !c.reported then
      let ix := c.index
      let k := c.constraints.findIdx fun (b, found) => !c.exactly ix b found
      s!"no: the counterexamples of constraint {k + 1} are not as listed"
    else if c.stratified then "right"
    else if c.folds.isEmpty then "stable"
    else "no: an aggregate is not stratified"
  else complaint c

def main : IO UInt32 := do
  let input ← IO.getStdin
  let output ← IO.getStdout
  let mut bad := false
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    match claim line with
    | .ok c =>
      let v := verdict c
      bad := bad || v.startsWith "no"
      output.putStrLn v
    | .error e =>
      bad := true
      output.putStrLn s!"error: {e}"
    output.flush
  pure (if bad then 1 else 0)
