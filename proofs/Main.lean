import Checker
import Lean.Data.Json
/-!
# `check`: reads claims, prints verdicts

One claim to a line of standard input, as JSON; one verdict to a line of
standard output.  `check.py` writes the claims.  A claim is

    {"rules": [[HEAD, [ATOM...], [ATOM...], [[OP, TERM, TERM]...]]...],
     "level": {PREDICATE: NUMBER...},
     "answers": [[PREDICATE, [VALUE...], RULE, {VARIABLE: VALUE...}]...]}

with the answers in the order of their proofs.  An ATOM is [PREDICATE,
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
    let g := Nat.gcd n.natAbs d         -- equal numbers must be equal values
    pure (.num (n / g) (d / g))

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

def rule (j : Json) : Except String CRule := do
  let .arr #[head, .arr pos, .arr neg, .arr cmp] := j
    | throw s!"not a rule: {j.compress}"
  pure { head := ← atom head, pos := (← pos.mapM atom).toList,
         neg := (← neg.mapM atom).toList, compare := (← cmp.mapM comparison).toList }

def answer (age : Nat) (j : Json) : Except String (Fact Value × Why) := do
  let .arr #[.str p, .arr args, k, .obj vals] := j | throw s!"not an answer: {j.compress}"
  let vals ← vals.toList.mapM fun (x, v) => do pure (x, ← value v)
  pure ((p, (← args.mapM value).toList), { age, rule := ← k.getNat?, vals })

def claim (line : String) : Except String Claim := do
  let j ← Json.parse line
  let rules ← (← j.getObjVal? "rules").getArr?
  let level ← (← j.getObjVal? "level").getObj?
  let answers ← (← j.getObjVal? "answers").getArr?
  let mut levels := ∅
  for (p, n) in level.toList do
    levels := levels.insert p (← n.getNat?)
  let mut facts := ∅
  for h : i in [0:answers.size] do
    let (f, w) ← answer i answers[i]
    facts := facts.insert f w
  pure { rules := (← rules.mapM rule).toList, level := levels, answers := facts }

def Value.show : Value → String
  | .num n 1 => toString n
  | .num n d => s!"{n}/{d}"
  | .str s => s

def Fact.show (f : Fact Value) : String :=
  s!"{f.1}({", ".intercalate (f.2.map Value.show)})"

/-- `right` and `stable` are the two theorems at the end of Checker.lean. -/
def verdict (c : Claim) : String :=
  if c.accepts then "right"
  else if c.consistent then "stable"
  else match c.unsupported with
    | some f => s!"no: nothing older gives {Fact.show f}"
    | none => match c.unfinished with
      | some r => s!"no: an answer is missing from {r.head.pred}/{r.head.args.length}"
      | none => "no"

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
