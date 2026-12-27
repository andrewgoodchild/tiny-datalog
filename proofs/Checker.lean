import Proofs.Aggregation
import Proofs.Repair
import Std.Data.HashMap
import Std.Data.HashSet
/-!
# A checker for answers, proved right

The other files are about algorithms.  This one is about *answers*: it
takes a program and what some engine, in any language, says follows from
it, and `accepts` them only if they are exactly right
(`accepted_answers_are_right`).  How the engine found them is no concern
of it.

Two things are checked.  Every answer must follow by some rule from
answers *older than itself*; the engine's side says which rule and which
values (`Why`), so that this is a lookup and not a search.  And running
every rule once must give nothing that is not already an answer.  A
wrong `Why` can make a right answer be refused, never a wrong one
accepted.  An aggregate needs no `Why`: the checker works out every
group for itself.

An engine also says how each integrity constraint is broken, if it is.
`reported` checks that against the answers: every counterexample listed is
one, and there are no others (`counterexamples_are_right`).
-/

namespace Datalog.Checker
open Std (HashMap HashSet)

/-! ## What a program is, and what it means -/

deriving instance Hashable for Rat

/-- A number, exactly (every float is a fraction), or a string. -/
inductive Value where
  | num (q : Rat)
  | str (s : String)
  deriving DecidableEq, Hashable, Inhabited

inductive Op where
  | lt | le | eq | ne

/-- Numbers compare as numbers and strings by code point.  A number
    against a string is an error in every engine, so there are no answers
    to check; here it is just false. -/
def Op.holds : Op → Value → Value → Bool
  | .eq, a, b => a = b
  | .ne, a, b => a ≠ b
  | .lt, .num a, .num b => a < b
  | .le, .num a, .num b => a ≤ b
  | .lt, .str a, .str b => a < b
  | .le, .str a, .str b => ¬ b < a
  | _, _, _ => false

/-- `pos, not neg, compare` -/
structure Body where
  pos : List (Atom Value)
  neg : List (Atom Value)
  compare : List (Op × Term Value × Term Value)

/-- `head :- body.`  A fact is a rule with an empty body. -/
structure CRule extends Body where
  head : Atom Value

def Body.passes (r : Body) (s : String → Value) : Bool :=
  r.compare.all fun (op, a, b) => op.holds (a.fill s) (b.fill s)

/-- The ground rules a program without aggregates stands for: each rule,
    with every way of filling in its variables that the comparisons
    allow. -/
def plain (P : List CRule) : NProgram (Fact Value) :=
  fun g => ∃ r ∈ P, ∃ s : String → Value, r.passes s = true ∧
    g = ⟨r.head.fill s, r.pos.map (Atom.fill s), r.neg.map (Atom.fill s)⟩

/-! ### Aggregates -/

inductive Func where
  | count | sum | min | max

/-- `a` cut to 53 binary digits, to the nearest, and to the even one of
    two that are as near. -/
def to53 (a : Nat) : Nat :=
  let unit := 2 ^ (a.log2 - 52)
  let cut := a / unit
  let rest := a % unit
  if 2 * rest > unit ∨ (2 * rest = unit ∧ cut % 2 = 1) then (cut + 1) * unit
  else cut * unit

/-- What was cut off or added is at most half a unit. -/
theorem to53_near (a : Nat) :
    2 * to53 a ≤ 2 * a + 2 ^ (a.log2 - 52) ∧ 2 * a ≤ 2 * to53 a + 2 ^ (a.log2 - 52) := by
  unfold to53
  generalize e : 2 ^ (a.log2 - 52) = unit
  have pos : 0 < unit := e ▸ Nat.two_pow_pos _
  have split := Nat.div_add_mod a unit
  have less := Nat.mod_lt a pos
  have : (a / unit + 1) * unit = unit * (a / unit) + unit := by
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
  have : a / unit * unit = unit * (a / unit) := Nat.mul_comm ..
  dsimp only
  split <;> omega

/-- What an engine gives for a sum of numbers.  Integers are added
    exactly.  With a fraction among them the exact sum is rounded once,
    to the nearest float: floats have a power of 2 for a denominator, so
    that is to round the numerator. -/
def total (qs : List Rat) : Rat :=
  let exact := qs.foldr (· + ·) 0
  if qs.all (·.den = 1) then exact
  else mkRat (exact.num.sign * to53 exact.num.natAbs) exact.den

/-- `v` is the count, sum, min or max of `vs`.  A sum of strings, or the
    least of a string and a number, is nothing. -/
def Func.Of (vs : List Value) (v : Value) : Func → Prop
  | .count => v = .num vs.length
  | .sum => ∃ qs : List Rat, vs = qs.map .num ∧ v = .num (total qs)
  | .min => v ∈ vs ∧ ∀ w ∈ vs, Op.le.holds v w = true
  | .max => v ∈ vs ∧ ∀ w ∈ vs, Op.le.holds w v = true

/-- `pred(before, func(over), after) :- body.` -/
structure CFold extends Body where
  pred : String
  before : List (Term Value)
  func : Func
  over : String
  after : List (Term Value)

/-- What the solution `s` is grouped by: the plain arguments. -/
def CFold.key (r : CFold) (s : String → Value) : List Value × List Value :=
  (r.before.map (Term.fill s), r.after.map (Term.fill s))

def CFold.fact (r : CFold) (k : List Value × List Value) (v : Value) : Fact Value :=
  (r.pred, k.1 ++ v :: k.2)

abbrev Values := List (String × Value)

def look (vals : Values) (x : String) : Value := (vals.lookup x).getD default

def varsOf (args : List (Term Value)) : List String :=
  args.filterMap fun | .var x => some x | .const _ => none

/-- The variables a body binds. -/
def Body.bound (b : Body) : List String := b.pos.flatMap (varsOf ·.args)

/-- `s` is a solution of the body, among the facts `M`... -/
def Body.Solved (b : Body) (M : DB (Fact Value)) (s : String → Value) : Prop :=
  (∀ a ∈ b.pos, M (a.fill s)) ∧ (∀ a ∈ b.neg, ¬ M (a.fill s)) ∧ b.passes s = true

/-- ...and this is it, written down. -/
def Body.row (b : Body) (s : String → Value) : Values := b.bound.map fun x => (x, s x)

/-- `f` is what the rule gives for some group: a group has at least one
    solution, `s`, and `rows` are all of its solutions, each once. -/
def CFold.Gives (r : CFold) (M : DB (Fact Value)) (f : Fact Value) : Prop :=
  ∃ s, r.Solved M s ∧ ∃ rows : List Values, rows.Nodup ∧
    (∀ row, row ∈ rows ↔ ∃ t, r.Solved M t ∧ r.key t = r.key s ∧ row = r.row t) ∧
    ∃ v, r.func.Of (rows.map (look · r.over)) v ∧ f = r.fact (r.key s) v

/-- What a program means.  Look at the finished answers, `M`: every `not`
    is settled (lesson 5's reduct), every aggregate has its value, and
    what is left is ordinary rules. -/
def meaning (P : List CRule) (A : List CFold) : Aggregation.Reading (Fact Value) :=
  fun M g => reduct (plain P) M g ∨ (g.body = [] ∧ ∃ r ∈ A, r.Gives M g.head)

/-! ## The checker -/

/-- Why a fact is an answer: rule number `rule`, with `vals` for its
    variables.  `age` is the fact's place in the order of the proofs. -/
structure Why where
  age : Nat
  rule : Nat
  vals : Values

structure Claim where
  rules : List CRule
  folds : List CFold
  level : HashMap String Nat
  answers : HashMap (Fact Value) Why
  /-- `:- body.`, and the counterexamples the engine found -/
  constraints : List (Body × List Values) := []

def Claim.has (c : Claim) (f : Fact Value) : Bool := c.answers.contains f

/-- Does the rule named give the fact, from older answers? -/
def Claim.supported (c : Claim) (rules : Array CRule) (f : Fact Value) (w : Why) : Bool :=
  match rules[w.rule]? with
  | none => false
  | some r =>
    let s := look w.vals
    decide (r.head.fill s = f) && r.passes s &&
      r.neg.all (fun a => !c.has (a.fill s)) &&
      r.pos.all fun a => match c.answers[a.fill s]? with
        | some older => decide (older.age < w.age)
        | none => false

/-- Fit a literal's arguments to a fact's values: `core.match`. -/
def fit : List (Term Value) → List Value → Values → Option Values
  | [], [], vals => some vals
  | .const c :: ts, v :: vs, vals => if c = v then fit ts vs vals else none
  | .var x :: ts, v :: vs, vals =>
    match vals.lookup x with
    | some u => if u = v then fit ts vs vals else none
    | none => fit ts vs ((x, v) :: vals)
  | _, _, _ => none

/-- An index: the facts of a predicate, and those with a given value in a
    given place. -/
abbrev Key := String × Option (Value × Nat)
abbrev Index := HashMap Key (List (List Value))

def keys (f : Fact Value) : List Key :=
  (f.1, none) :: f.2.zipIdx.map fun p => (f.1, some p)

def Index.add (ix : Index) (p : Key × List Value) : Index :=
  ix.insert p.1 (p.2 :: ix.getD p.1 [])

def index (facts : List (Fact Value)) : Index :=
  (facts.flatMap fun f => (keys f).map (·, f.2)).foldl Index.add ∅

/-- The first argument whose value is known, and its place. -/
def known : List (Term Value) → Values → Nat → Option (Value × Nat)
  | [], _, _ => none
  | .const c :: _, _, i => some (c, i)
  | .var x :: ts, vals, i =>
    match vals.lookup x with
    | some v => some (v, i)
    | none => known ts vals (i + 1)

/-- Is `ok` true of every way to match a body? -/
def everyMatch (ix : Index) (ok : Values → Bool) : List (Atom Value) → Values → Bool
  | [], vals => ok vals
  | a :: rest, vals =>
    (ix.getD (a.pred, known a.args vals 0) []).all fun t =>
      match fit a.args t vals with
      | some more => everyMatch ix ok rest more
      | none => true

/-- Every way to match a body, as a list. -/
def allMatches (ix : Index) : List (Atom Value) → Values → List Values
  | [], vals => [vals]
  | a :: rest, vals =>
    (ix.getD (a.pred, known a.args vals 0) []).flatMap fun t =>
      match fit a.args t vals with
      | some more => allMatches ix rest more
      | none => []

/-- Every variable of a `not`, of a comparison and of `others` is in a
    positive literal. -/
def Body.safe (b : Body) (others : List String) : Bool :=
  (others ++ b.neg.flatMap (varsOf ·.args) ++
    b.compare.flatMap fun (_, a, b) => varsOf [a, b]).all b.bound.contains

/-- Does the rule give nothing that is not an answer already? -/
def Claim.closed (c : Claim) (ix : Index) (r : CRule) : Bool :=
  r.safe (varsOf r.head.args) && everyMatch ix (fun vals =>
    let s := look vals
    !r.passes s || r.neg.any (fun a => c.has (a.fill s)) || c.has (r.head.fill s)) r.pos []

/-- `Body.Solved`, looked up. -/
def Claim.solved (c : Claim) (b : Body) (s : String → Value) : Bool :=
  b.pos.all (fun a => c.has (a.fill s)) && b.neg.all (fun a => !c.has (a.fill s)) && b.passes s

/-- Are the solutions of the body the ones in `found`, and no others? -/
def Claim.exactly (c : Claim) (ix : Index) (b : Body) (found : List Values) : Bool :=
  let listed := HashSet.ofList (found.map fun v => b.row (look v))
  b.safe [] && found.all (fun v => c.solved b (look v)) && everyMatch ix (fun vals =>
    let s := look vals
    !b.passes s || b.neg.any (fun a => c.has (a.fill s)) || listed.contains (b.row s)) b.pos []

/-- Every solution of the body, once. -/
def Claim.rows (c : Claim) (ix : Index) (b : Body) : List Values :=
  (HashSet.ofList (((allMatches ix b.pos []).map fun m => b.row (look m)).filter
    fun row => c.solved b (look row))).toList

/-- The value of an aggregate, if it has one. -/
def Func.value (vs : List Value) : Func → Option Value
  | .count => some (.num vs.length)
  | .sum =>
    let qs := vs.filterMap fun | .num q => some q | .str _ => none
    if qs.length = vs.length then some (.num (total qs)) else none
  | .min => best vs fun a b => Op.le.holds a b
  | .max => best vs fun a b => Op.le.holds b a
where
  /-- One pass finds the best, and another sees that it is. -/
  best (vs : List Value) (le : Value → Value → Bool) : Option Value :=
    match vs with
    | [] => none
    | v :: rest =>
      let b := rest.foldl (fun b w => if le b w then b else w) v
      if vs.contains b && vs.all (le b) then some b else none

/-- The rows with each key. -/
def groups [BEq K] [Hashable K] (key : Values → K) (rows : List Values) : HashMap K (List Values) :=
  rows.foldr (fun row m => m.insert (key row) (row :: m.getD (key row) [])) ∅

/-- What the rule gives for each group; `none` where that is nothing. -/
def Claim.results (c : Claim) (ix : Index) (r : CFold) : List (Option (Fact Value)) :=
  let rows := c.rows ix r.toBody
  let key := fun row => r.key (look row)
  let gs := groups key rows
  (HashSet.ofList (rows.map key)).toList.map fun k =>
    (r.func.value ((gs.getD k []).map (look · r.over))).map (r.fact k)

def Claim.levelOf (c : Claim) (f : Fact Value) : Nat := c.level.getD f.1 0

/-- Negation looks only at lower strata, and so does an aggregate. -/
def Claim.stratified (c : Claim) : Bool :=
  let level := fun p => c.level.getD p 0
  (c.rules.all fun r =>
    r.pos.all (fun a => decide (level a.pred ≤ level r.head.pred)) &&
      r.neg.all fun a => decide (level a.pred < level r.head.pred)) &&
  c.folds.all fun r => (r.pos ++ r.neg).all fun a => decide (level a.pred < level r.pred)

/-- What the aggregates give, rule by rule. -/
abbrev Results := List (CFold × List (Option (Fact Value)))

def Claim.folded (c : Claim) (ix : Index) : Results :=
  c.folds.map fun r => (r, c.results ix r)

def Results.facts (rs : Results) : HashSet (Fact Value) :=
  HashSet.ofList (rs.flatMap fun p => p.2.filterMap id)

/-- The first complaint, if there is one. -/
def Claim.unsupported (c : Claim) (rs : Results) : Option (Fact Value) :=
  let rules := c.rules.toArray
  let given := rs.facts
  (c.answers.toList.find? fun (f, w) =>
    !(given.contains f || c.supported rules f w)).map (·.1)

/-- The predicate of the first rule with something to add, and its number
    of arguments. -/
def Claim.unfinished (c : Claim) (ix : Index) (rs : Results) : Option (String × Nat) :=
  ((c.rules.find? fun r => !c.closed ix r).map fun r => (r.head.pred, r.head.args.length)).or
    ((rs.find? fun (r, given) => !(r.safe (r.over :: varsOf (r.before ++ r.after)) &&
      given.all fun f => (f.map c.has).getD false)).map
        fun (r, _) => (r.pred, r.before.length + 1 + r.after.length))

def Claim.index (c : Claim) : Index := Checker.index (c.answers.toList.map (·.1))

/-- The answers give themselves back: with no aggregates, a stable model
    (lesson 5). -/
def Claim.consistent (c : Claim) : Bool :=
  let ix := c.index
  let rs := c.folded ix
  (c.unsupported rs).isNone && (c.unfinished ix rs).isNone

def Claim.accepts (c : Claim) : Bool := c.stratified && c.consistent

/-- Are the counterexamples of every constraint as the engine says? -/
def Claim.reported (c : Claim) : Bool :=
  let ix := c.index
  c.constraints.all fun (b, found) => c.exactly ix b found

/-! ## Why it can be believed -/

/-- What `fit` and the join have worked out so far agrees with `s`. -/
def Agrees (vals : Values) (s : String → Value) : Prop :=
  ∀ x v, vals.lookup x = some v → s x = v

theorem fit_finds {s : String → Value} : ∀ (ts : List (Term Value)) (vals : Values),
    Agrees vals s → ∃ more, fit ts (ts.map (Term.fill s)) vals = some more ∧
      Agrees more s ∧ (∀ x, (vals.lookup x).isSome → (more.lookup x).isSome) ∧
      ∀ x, .var x ∈ ts → (more.lookup x).isSome := by
  intro ts
  induction ts with
  | nil => intro vals h; exact ⟨vals, rfl, h, fun _ h => h, fun _ h => nomatch h⟩
  | cons t ts ih =>
    intro vals h
    cases t with
    | const c =>
      obtain ⟨more, e, ag, up, all⟩ := ih vals h
      refine ⟨more, by simpa [fit, Term.fill] using e, ag, up, fun x hx => ?_⟩
      cases hx with
      | tail _ hx => exact all x hx
    | var y =>
      cases hy : vals.lookup y with
      | some u =>
        obtain ⟨more, e, ag, up, all⟩ := ih vals h
        have : s y = u := h y u hy
        refine ⟨more, by simpa [fit, Term.fill, hy, this] using e, ag, up, fun x hx => ?_⟩
        cases hx with
        | head => exact up y (by simp [hy])
        | tail _ hx => exact all x hx
      | none =>
        have h' : Agrees ((y, s y) :: vals) s := by
          intro x v hx
          rw [List.lookup_cons] at hx
          split at hx
          · rename_i e; cases hx; rw [eq_of_beq e]
          · exact h x v hx
        obtain ⟨more, e, ag, up, all⟩ := ih _ h'
        refine ⟨more, by simpa [fit, Term.fill, hy] using e, ag, fun x hx => ?_, fun x hx => ?_⟩
        · refine up x ?_
          rw [List.lookup_cons]
          split
          · rfl
          · exact hx
        · cases hx with
          | head => exact up y (by simp)
          | tail _ hx => exact all x hx

theorem known_right {s : String → Value} {vals : Values} (h : Agrees vals s) :
    ∀ (ts : List (Term Value)) (i : Nat) (p : Value × Nat), known ts vals i = some p →
      p ∈ (ts.map (Term.fill s)).zipIdx i := by
  intro ts
  induction ts with
  | nil => intro i p e; cases e
  | cons t ts ih =>
    intro i p e
    rw [List.map_cons, List.zipIdx_cons]
    cases t with
    | const c => cases e; exact .head _
    | var x =>
      unfold known at e
      split at e
      · rename_i v hv; cases e; rw [Term.fill, h x v hv]; exact .head _
      · exact .tail _ (ih _ _ e)

theorem add_keeps : ∀ (ps : List (Key × List Value)) (ix : Index) k t,
    (k, t) ∈ ps ∨ t ∈ ix.getD k [] → t ∈ (ps.foldl Index.add ix).getD k [] := by
  intro ps
  induction ps with
  | nil => intro ix k t h; exact h.resolve_left (fun h => nomatch h)
  | cons p ps ih =>
    intro ix k t h
    refine ih _ k t ?_
    have : (k, t) = p ∨ t ∈ ix.getD k [] → t ∈ (ix.add p).getD k [] := by
      intro h
      unfold Index.add
      rw [HashMap.getD_insert]
      split
      · rename_i e
        have e := eq_of_beq e
        cases h with
        | inl h => rw [← h]; exact .head _
        | inr h => rw [e]; exact .tail _ h
      · rename_i e
        cases h with
        | inl h => exact absurd (by rw [← h]; exact BEq.rfl) e
        | inr h => exact h
    cases h with
    | inl h => cases h with
      | head => exact .inr (this (.inl rfl))
      | tail _ h => exact .inl h
    | inr h => exact .inr (this (.inr h))

/-- The index leaves out no fact that a literal could match. -/
theorem index_finds {facts : List (Fact Value)} {s : String → Value} {vals : Values}
    (h : Agrees vals s) (a : Atom Value) (hf : a.fill s ∈ facts) :
    a.args.map (Term.fill s) ∈ (index facts).getD (a.pred, known a.args vals 0) [] := by
  refine add_keeps _ _ _ _ (.inl (List.mem_flatMap.mpr ⟨_, hf, List.mem_map.mpr
    ⟨(a.pred, known a.args vals 0), ?_, rfl⟩⟩))
  cases e : known a.args vals 0 with
  | none => exact .head _
  | some p => exact .tail _ (List.mem_map.mpr ⟨p, known_right h _ _ _ e, rfl⟩)

/-- The join misses nothing: whatever way `s` there is to match the body,
    one of the matches is it. -/
theorem matches_finds {facts : List (Fact Value)} {s : String → Value} :
    ∀ (body : List (Atom Value)) (vals : Values), Agrees vals s →
    (∀ a ∈ body, a.fill s ∈ facts) → ∃ more ∈ allMatches (index facts) body vals,
      Agrees more s ∧ (∀ x, (vals.lookup x).isSome → (more.lookup x).isSome) ∧
      ∀ a ∈ body, ∀ x, .var x ∈ a.args → (more.lookup x).isSome := by
  intro body
  induction body with
  | nil => intro vals h _; exact ⟨vals, .head _, h, fun _ h => h, fun _ h => nomatch h⟩
  | cons a rest ih =>
    intro vals h hf
    obtain ⟨more, e, ag, up, all⟩ := fit_finds a.args vals h
    obtain ⟨last, hl, ag', up', all'⟩ := ih more ag fun b hb => hf b (.tail _ hb)
    refine ⟨last, List.mem_flatMap.mpr ⟨_, index_finds h a (hf a (.head _)), by rw [e]; exact hl⟩,
      ag', fun x hx => up' x (up x hx), fun b hb x hx => ?_⟩
    cases hb with
    | head => exact up' x (all x hx)
    | tail _ hb => exact all' b hb x hx

/-- `everyMatch` asks about each of them, without making the list. -/
theorem everyMatch_all {ix : Index} {ok : Values → Bool} : ∀ (body : List (Atom Value))
    (vals : Values), everyMatch ix ok body vals = (allMatches ix body vals).all ok := by
  intro body
  induction body with
  | nil => intro vals; simp [everyMatch, allMatches]
  | cons a rest ih =>
    intro vals
    rw [everyMatch, allMatches, List.all_flatMap]
    congr 1; funext t
    cases fit a.args t vals with
    | none => rfl
    | some more => exact ih more

theorem fill_same {s t : String → Value} {args : List (Term Value)}
    (h : ∀ x, .var x ∈ args → s x = t x) :
    args.map (Term.fill s) = args.map (Term.fill t) :=
  List.map_congr_left fun a ha => by
    cases a with
    | var x => exact h x ha
    | const c => rfl

theorem mem_varsOf {args : List (Term Value)} (h : .var x ∈ args) : x ∈ varsOf args :=
  List.mem_filterMap.mpr ⟨_, h, rfl⟩

theorem of_varsOf {args : List (Term Value)} (h : x ∈ varsOf args) : .var x ∈ args := by
  obtain ⟨a, ha, e⟩ := List.mem_filterMap.mp h
  cases a with
  | var y => cases e; exact ha
  | const c => cases e

/-- Every answer is an answer in the list the checker goes through. -/
theorem mem_facts {c : Claim} : f ∈ c.answers.toList.map (·.1) ↔ c.has f = true := by
  rw [Claim.has, HashMap.map_fst_toList_eq_keys, HashMap.mem_keys, HashMap.mem_iff_contains]

theorem mem_bound {b : Body} (ha : a ∈ b.pos) (hx : .var x ∈ a.args) : x ∈ b.bound :=
  List.mem_flatMap.mpr ⟨a, ha, mem_varsOf hx⟩

/-- Every solution is among the matches, as far as the body's variables
    go. -/
theorem match_is {c : Claim} {b : Body} {s : String → Value}
    (pos : ∀ a ∈ b.pos, c.has (a.fill s) = true) :
    ∃ m ∈ allMatches c.index b.pos [], ∀ x ∈ b.bound, look m x = s x := by
  obtain ⟨m, hm, ag, _, all⟩ := matches_finds (s := s) b.pos []
    (fun _ _ h => nomatch h) (fun a ha => mem_facts.mpr (pos a ha))
  refine ⟨m, hm, fun x hx => ?_⟩
  obtain ⟨a, ha, hx⟩ := List.mem_flatMap.mp hx
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (all a ha x (of_varsOf hx))
  rw [look, hv]; exact (ag x v hv).symm

/-- In a safe rule, nothing depends on more than those variables. -/
theorem safe_same {b : Body} {others : List String} (safe : b.safe others = true)
    {s t : String → Value} (h : ∀ x ∈ b.bound, s x = t x) :
    (∀ x ∈ others, s x = t x) ∧ (∀ a ∈ b.pos, a.fill s = a.fill t) ∧
    (∀ a ∈ b.neg, a.fill s = a.fill t) ∧ b.passes s = b.passes t := by
  have same : ∀ x, x ∈ others ++ b.neg.flatMap (varsOf ·.args) ++
      b.compare.flatMap (fun (_, a, b) => varsOf [a, b]) → s x = t x := fun x hx =>
    h x (List.contains_iff_mem.mp (List.all_eq_true.mp safe x hx))
  refine ⟨fun x hx => same x (List.mem_append_left _ (List.mem_append_left _ hx)),
    fun a ha => ?_, fun a ha => ?_, ?_⟩
  · unfold Atom.fill; rw [fill_same fun x hx => h x (mem_bound ha hx)]
  · unfold Atom.fill
    rw [fill_same fun x hx => same x (List.mem_append_left _ (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨a, ha, mem_varsOf hx⟩)))]
  · unfold Body.passes
    rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
    refine forall_congr' fun ⟨op, a, b⟩ => forall_congr' fun hc => ?_
    have e := fill_same (args := [a, b]) (s := s) (t := t) fun x hx =>
      same x (List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, hc, mem_varsOf hx⟩))
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at e
    simp only [e.1, e.2]

theorem closed_right {c : Claim} {r : CRule} (h : c.closed c.index r = true)
    {s : String → Value} (pass : r.passes s = true)
    (pos : ∀ a ∈ r.pos, c.has (a.fill s) = true)
    (neg : ∀ a ∈ r.neg, ¬ c.has (a.fill s) = true) : c.has (r.head.fill s) = true := by
  unfold Claim.closed at h
  rw [Bool.and_eq_true, everyMatch_all] at h
  obtain ⟨safe, h⟩ := h
  obtain ⟨m, hm, same⟩ := match_is pos
  obtain ⟨head, _, negs, passes⟩ := safe_same safe same
  have ok := List.all_eq_true.mp h m hm
  have head : r.head.fill (look m) = r.head.fill s := by
    unfold Atom.fill; rw [fill_same fun x hx => head x (mem_varsOf hx)]
  simp only [passes, pass, Bool.not_true, Bool.false_or, Bool.or_eq_true, List.any_eq_true] at ok
  cases ok with
  | inl ok => obtain ⟨a, ha, h⟩ := ok; exact absurd (negs a ha ▸ h) (neg a ha)
  | inr ok => exact head ▸ ok

/-! ### Aggregates: the groups are complete, and their values the only ones -/

theorem look_row {b : Body} {s : String → Value} : ∀ x ∈ b.bound, look (b.row s) x = s x := by
  unfold Body.row
  generalize b.bound = l
  induction l with
  | nil => exact fun _ h => nomatch h
  | cons y l ih =>
    intro x hx
    rw [look, List.map_cons, List.lookup_cons]
    split
    · rename_i e; rw [eq_of_beq e]; rfl
    · rename_i e
      cases hx with
      | head => simp at e
      | tail _ hx => exact ih x hx

theorem solved_iff {c : Claim} {b : Body} {s : String → Value} :
    c.solved b s = true ↔ b.Solved (c.has · = true) s := by
  simp [Claim.solved, Body.Solved, and_assoc]

theorem solved_same {M : DB (Fact Value)} {b : Body} (safe : b.safe others = true)
    {s t : String → Value} (h : ∀ x ∈ b.bound, s x = t x) (hs : b.Solved M s) : b.Solved M t := by
  obtain ⟨_, pos, neg, pass⟩ := safe_same safe h
  exact ⟨fun a ha => pos a ha ▸ hs.1 a ha, fun a ha => neg a ha ▸ hs.2.1 a ha, pass ▸ hs.2.2⟩

/-- `rows` are the solutions, all of them... -/
theorem mem_rows {c : Claim} {b : Body} (safe : b.safe others = true) {row : Values} :
    row ∈ c.rows c.index b ↔ ∃ t, b.Solved (c.has · = true) t ∧ row = b.row t := by
  rw [Claim.rows, HashSet.mem_toList, HashSet.mem_ofList, List.contains_iff_mem, List.mem_filter,
    List.mem_map]
  constructor
  · rintro ⟨⟨m, _, rfl⟩, ok⟩
    exact ⟨look m, solved_same safe look_row (solved_iff.mp ok), rfl⟩
  · rintro ⟨t, ht, rfl⟩
    obtain ⟨m, hm, same⟩ := match_is ht.1
    exact ⟨⟨m, hm, List.map_congr_left fun x hx => by rw [same x hx]⟩,
      solved_iff.mpr (solved_same safe (fun x hx => (look_row x hx).symm) ht)⟩

/-- ...once each. -/
theorem rows_nodup {c : Claim} {ix : Index} {b : Body} : (c.rows ix b).Nodup :=
  HashSet.distinct_toList.imp fun h => by simpa using h

theorem groups_right [BEq K] [Hashable K] [LawfulBEq K] [LawfulHashable K] {key : Values → K}
    {rows : List Values} {k : K} :
    (groups key rows).getD k [] = rows.filter (key · == k) := by
  induction rows with
  | nil => simp [groups]
  | cons row rows ih =>
    have : groups key (row :: rows) =
      (groups key rows).insert (key row) (row :: (groups key rows).getD (key row) []) := rfl
    rw [this, HashMap.getD_insert, List.filter_cons]
    split
    · rename_i e; rw [← eq_of_beq e] at ih ⊢; rw [ih]
    · exact ih

theorem nums_eq : ∀ {vs : List Value},
    (vs.filterMap fun | .num q => some q | .str _ => none).length = vs.length →
    vs = (vs.filterMap fun | .num q => some q | .str _ => none).map .num := by
  intro vs
  induction vs with
  | nil => exact fun _ => rfl
  | cons v vs ih =>
    intro h
    cases v with
    | num q =>
      simp only [List.filterMap_cons, List.length_cons, Nat.add_right_cancel_iff] at h
      simp only [List.filterMap_cons, List.map_cons, ← ih h]
    | str s =>
      have := List.length_filterMap_le (fun | Value.num q => some q | .str _ => none) vs
      simp only [List.filterMap_cons, List.length_cons] at h
      omega

theorem best_is {vs : List Value} (h : Func.value.best vs le = some v) :
    v ∈ vs ∧ ∀ w ∈ vs, le v w = true := by
  unfold Func.value.best at h
  split at h
  · cases h
  · dsimp only at h
    split at h
    · rename_i ok
      cases h
      rw [Bool.and_eq_true, List.contains_iff_mem, List.all_eq_true] at ok
      exact ok
    · cases h

/-- What `value` works out is what the aggregate means... -/
theorem value_of {f : Func} (h : f.value vs = some v) : f.Of vs v := by
  cases f with
  | count => cases h; rfl
  | sum =>
    simp only [Func.value] at h
    split at h
    · rename_i e; cases h; exact ⟨_, nums_eq e, rfl⟩
    · cases h
  | min => exact best_is h
  | max => exact best_is h

theorem le_antisymm {v w : Value} (h : Op.le.holds v w = true) (h' : Op.le.holds w v = true) :
    v = w := by
  cases v <;> cases w <;> simp only [Op.holds, decide_eq_true_eq, Bool.false_eq_true] at h h'
  · rw [Rat.le_antisymm h h']
  · rw [Std.le_antisymm (Std.not_lt.mp h) (Std.not_lt.mp h')]

theorem total_perm {ps qs : List Rat} (h : ps.Perm qs) : total ps = total qs := by
  have sum : ps.foldr (· + ·) 0 = qs.foldr (· + ·) 0 :=
    h.foldr_eq' (fun x _ y _ z => Rat.add_left_comm y x z) 0
  have ints : ps.all (·.den = 1) = qs.all (·.den = 1) := by
    rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
    exact forall_congr' fun q => by rw [h.mem_iff]
  unfold total; rw [sum, ints]

/-- ...and nothing else is, in whatever order the group is listed. -/
theorem of_unique {f : Func} (h : f.Of vs v) (h' : f.Of ws w) (p : vs.Perm ws) : v = w := by
  cases f with
  | count => rw [h, h', p.length_eq]
  | sum =>
    obtain ⟨qs, rfl, rfl⟩ := h
    obtain ⟨rs, rfl, rfl⟩ := h'
    have := p.filterMap fun | .num q => some q | .str _ => none
    simp only [List.filterMap_map, Function.comp_def, List.filterMap_some] at this
    rw [total_perm this]
  | min => exact le_antisymm (h.2 w (p.mem_iff.mpr h'.1)) (h'.2 v (p.mem_iff.mp h.1))
  | max => exact le_antisymm (h'.2 v (p.mem_iff.mp h.1)) (h.2 w (p.mem_iff.mpr h'.1))

/-- **What the checker works out for an aggregate rule is what the rule
    gives**, for every group and for nothing else. -/
theorem results_right {c : Claim} {r : CFold}
    (safe : r.safe (r.over :: varsOf (r.before ++ r.after)) = true)
    (some' : ∀ o ∈ c.results c.index r, o ≠ none) {f : Fact Value} :
    some f ∈ c.results c.index r ↔ r.Gives (c.has · = true) f := by
  have key_row : ∀ t, r.key (look (r.row t)) = r.key t := fun t => by
    have := (safe_same safe (look_row (s := t))).1
    unfold CFold.key
    rw [fill_same fun x hx => this x (.tail _ (mem_varsOf (List.mem_append_left _ hx))),
      fill_same fun x hx => this x (.tail _ (mem_varsOf (List.mem_append_right _ hx)))]
  -- the group with the key of `s`, listed
  have group : ∀ s row, row ∈ ((c.rows c.index r.toBody).filter fun row => r.key (look row) == r.key s) ↔
      ∃ t, r.Solved (c.has · = true) t ∧ r.key t = r.key s ∧ row = r.row t := by
    intro s row
    rw [List.mem_filter, mem_rows safe]
    constructor
    · rintro ⟨⟨t, ht, rfl⟩, e⟩
      exact ⟨t, ht, by rw [← key_row]; exact eq_of_beq e, rfl⟩
    · rintro ⟨t, ht, e, rfl⟩
      exact ⟨⟨t, ht, rfl⟩, by rw [key_row, e]; exact BEq.rfl⟩
  have nodup : ∀ s, ((c.rows c.index r.toBody).filter fun row => r.key (look row) == r.key s).Nodup :=
    fun s => rows_nodup.sublist List.filter_sublist
  unfold Claim.results at some' ⊢
  simp only [groups_right] at some' ⊢
  constructor
  · intro h
    obtain ⟨k, hk, e⟩ := List.mem_map.mp h
    rw [HashSet.mem_toList, HashSet.mem_ofList, List.contains_iff_mem, List.mem_map] at hk
    obtain ⟨row, hrow, rfl⟩ := hk
    obtain ⟨s, hs, rfl⟩ := (mem_rows safe).mp hrow
    rw [key_row] at e
    obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp e
    exact ⟨s, hs, _, nodup s, group s, v, value_of hv, rfl⟩
  · rintro ⟨s, hs, rows, nd, all, v, hv, rfl⟩
    have hk : r.key s ∈ (HashSet.ofList ((c.rows c.index r.toBody).map
        fun row => r.key (look row))).toList := by
      rw [HashSet.mem_toList, HashSet.mem_ofList, List.contains_iff_mem, List.mem_map]
      exact ⟨r.row s, (mem_rows safe).mpr ⟨s, hs, rfl⟩, key_row s⟩
    have mem := List.mem_map_of_mem (f := fun k => (r.func.value
      (((c.rows c.index r.toBody).filter fun row => r.key (look row) == k).map (look · r.over))).map
        (r.fact k)) hk
    have := some' _ mem
    rw [ne_eq, Option.map_eq_none_iff] at this
    obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.mp this
    have same : rows.Perm _ := (List.perm_ext_iff_of_nodup nd (nodup s)).mpr fun row =>
      (all row).trans (group s row).symm
    rw [of_unique hv (value_of hw) (same.map _)]
    simpa only [hw, Option.map_some] using mem

/-! ### Counterexamples -/

/-- **What passes `exactly` is the list of the solutions**, whole. -/
theorem exactly_right {c : Claim} {b : Body} {found : List Values}
    (h : c.exactly c.index b found = true) (s : String → Value) :
    b.Solved (c.has · = true) s ↔ b.row s ∈ found.map fun v => b.row (look v) := by
  unfold Claim.exactly at h
  rw [Bool.and_eq_true, Bool.and_eq_true, everyMatch_all, List.all_eq_true, List.all_eq_true] at h
  obtain ⟨⟨safe, sound⟩, whole⟩ := h
  constructor
  · intro hs
    obtain ⟨m, hm, same⟩ := match_is hs.1
    have hm' := solved_same safe (fun x hx => (same x hx).symm) hs
    have row : b.row (look m) = b.row s := List.map_congr_left fun x hx => by rw [same x hx]
    have := whole m hm
    simp only [hm'.2.2, Bool.not_true, Bool.false_or, Bool.or_eq_true, List.any_eq_true,
      HashSet.contains_ofList, List.contains_iff_mem, row] at this
    exact this.resolve_left fun ⟨a, ha, h⟩ => hm'.2.1 a ha h
  · intro h
    obtain ⟨v, hv, e⟩ := List.mem_map.mp h
    refine solved_same safe (fun x hx => ?_) (solved_iff.mp (sound v hv))
    rw [← look_row (s := look v) x hx, e, look_row x hx]

/-! ### The theorems -/

/-- **Consistent answers give themselves back**, whether the program is
    stratified or not. -/
theorem consistent_settled {c : Claim} (h : c.consistent = true) :
    Aggregation.Settled (meaning c.rules c.folds) (c.has · = true) := by
  unfold Claim.consistent at h
  rw [Bool.and_eq_true, Option.isNone_iff_eq_none, Option.isNone_iff_eq_none] at h
  obtain ⟨sup, fin⟩ := h
  simp only [Claim.unsupported, Option.map_eq_none_iff, List.find?_eq_none] at sup
  simp only [Claim.unfinished, Option.or_eq_none_iff, Option.map_eq_none_iff,
    List.find?_eq_none] at fin
  obtain ⟨closed, folds⟩ := fin
  -- each aggregate rule is safe, and what it gives is an answer
  have folds : ∀ r ∈ c.folds, r.safe (r.over :: varsOf (r.before ++ r.after)) = true ∧
      ∀ o ∈ c.results c.index r, ∃ f, o = some f ∧ c.has f = true := by
    intro r hr
    have := folds (r, c.results c.index r) (List.mem_map.mpr ⟨r, hr, rfl⟩)
    simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true, List.all_eq_true] at this
    refine ⟨this.1, fun o ho => ?_⟩
    have := this.2 o ho
    cases o with
    | none => cases this
    | some f => exact ⟨f, rfl, this⟩
  have right : ∀ r ∈ c.folds, ∀ f,
      some f ∈ c.results c.index r ↔ r.Gives (c.has · = true) f := fun r hr f =>
    results_right (folds r hr).1 fun o ho => by
      obtain ⟨f, rfl, _⟩ := (folds r hr).2 o ho; exact fun h => nomatch h
  intro f
  constructor
  · -- each has older support, so each holds: lesson 30's theorem
    refine Repair.kept_hold (Kept := (c.has · = true)) (age := fun f => (c.answers[f]?).elim 0 (·.age)) ?_ f
    intro f hf
    rw [Claim.has, HashMap.contains_eq_isSome_getElem?, Option.isSome_iff_exists] at hf
    obtain ⟨w, hw⟩ := hf
    have := sup (f, w) (HashMap.mem_toList_iff_getElem?_eq_some.mpr hw)
    simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.or_eq_true] at this
    cases this with
    | inl given =>
      rw [Results.facts, HashSet.contains_ofList, List.contains_iff_mem, List.mem_flatMap] at given
      obtain ⟨p, hp, given⟩ := given
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hp
      obtain ⟨o, ho, e⟩ := List.mem_filterMap.mp given
      cases e
      exact ⟨⟨f, []⟩, .inr ⟨rfl, r, hr, (right r hr f).mp ho⟩, rfl, fun _ h => nomatch h⟩
    | inr this =>
      unfold Claim.supported at this
      split at this
      · cases this
      · rename_i r hr
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true'] at this
        obtain ⟨⟨⟨head, pass⟩, neg⟩, pos⟩ := this
        have hr : r ∈ c.rules := by
          rw [List.getElem?_toArray] at hr; exact List.mem_of_getElem? hr
        refine ⟨⟨r.head.fill (look w.vals), r.pos.map (Atom.fill (look w.vals))⟩,
          .inl ⟨_, ⟨r, hr, _, pass, rfl⟩, rfl, ?_⟩, head, ?_⟩
        · intro a ha
          obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
          simp [neg b hb]
        · intro b hb
          obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
          have := pos a ha
          split at this
          · rename_i older ho
            refine ⟨?_, ?_⟩
            · show c.has _ = true
              rw [Claim.has, HashMap.contains_eq_isSome_getElem?, ho]; rfl
            · simp only [ho, hw, Option.elim_some]; exact of_decide_eq_true this
          · cases this
  · -- no rule adds to them, so they are a model, and what is derived is
    -- inside every model
    refine holds_least (M := (c.has · = true)) ?_ f
    rintro g (⟨_, ⟨r, hr, s, pass, rfl⟩, rfl, neg⟩ | ⟨_, r, hr, gives⟩) pos
    · have := closed r hr
      simp only [Bool.not_eq_true', Bool.not_eq_false] at this
      exact closed_right this pass (fun a ha => pos _ (List.mem_map.mpr ⟨a, ha, rfl⟩))
        (fun a ha => neg _ (List.mem_map.mpr ⟨a, ha, rfl⟩))
    · obtain ⟨f, e, hf⟩ := (folds r hr).2 _ ((right r hr _).mpr gives)
      cases e; exact hf

/-- Without aggregates that is a stable model, as lesson 5 has it. -/
theorem consistent_stable {c : Claim} (h : c.consistent = true) (none : c.folds = []) :
    Stable (plain c.rules) (c.has · = true) := by
  have only : ∀ r, meaning c.rules c.folds (c.has · = true) r ↔
      reduct (plain c.rules) (c.has · = true) r := fun r =>
    ⟨fun h => h.elim id (fun ⟨_, r, hr, _⟩ => by rw [none] at hr; cases hr), fun h => .inl h⟩
  exact fun f => (consistent_settled h f).trans
    ⟨Holds.mono (fun r => (only r).mp) f, Holds.mono (fun r => (only r).mpr) f⟩

/-- What `stratified` checks is what lesson 13's theorem needs. -/
theorem stratified_right {c : Claim} (h : c.stratified = true) :
    Aggregation.Stratified (meaning c.rules c.folds) c.levelOf := by
  simp only [Claim.stratified, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    List.mem_append] at h
  obtain ⟨rules, folds⟩ := h
  constructor
  · rintro M g (⟨_, ⟨r, hr, s, _, rfl⟩, rfl, _⟩ | ⟨e, _⟩) a ha
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
      exact (rules r hr).1 b hb
    · rw [e] at ha; cases ha
  · rintro M N g (⟨_, ⟨r, hr, s, pass, rfl⟩, rfl, neg⟩ | ⟨e, r, hr, gives⟩) same
    · refine .inl ⟨_, ⟨r, hr, s, pass, rfl⟩, rfl, fun a ha n => neg a ha ((same a ?_).mpr n)⟩
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
      exact (rules r hr).2 b hb
    · obtain ⟨s, hs, rows, nd, all, v, hv, e'⟩ := gives
      have low : ∀ a, a ∈ r.pos ∨ a ∈ r.neg → ∀ t : String → Value,
          (M (a.fill t) ↔ N (a.fill t)) := fun a ha t => same _ (by
        rw [e']; exact folds r hr a ha)
      have solved : ∀ t, r.Solved M t ↔ r.Solved N t := fun t =>
        and_congr (forall_congr' fun a => forall_congr' fun ha => low a (.inl ha) t)
          (and_congr (forall_congr' fun a => forall_congr' fun ha =>
            not_congr (low a (.inr ha) t)) Iff.rfl)
      exact .inr ⟨e, r, hr, s, (solved s).mp hs, rows, nd, fun row => (all row).trans
        (exists_congr fun t => and_congr (solved t) Iff.rfl), v, hv, e'⟩

/-- **Accepted answers are right**: they are what evaluating the program,
    a stratum at a time, would give.  Nothing is missing and nothing is
    there that should not be. -/
theorem accepted_answers_are_right {c : Claim} (h : c.accepts = true) :
    ∀ f, c.has f = true ↔ Aggregation.eval (meaning c.rules c.folds) c.levelOf f := by
  rw [Claim.accepts, Bool.and_eq_true] at h
  have strat := stratified_right h.1
  exact Aggregation.one_meaning strat (consistent_settled h.2) (Aggregation.eval_settled strat)

/-- **And so are the counterexamples**: `s` breaks a constraint, in what
    the program means, exactly if it is one of those listed. -/
theorem counterexamples_are_right {c : Claim} (h : c.accepts = true) (r : c.reported = true)
    (hb : (b, found) ∈ c.constraints) (s : String → Value) :
    b.Solved (Aggregation.eval (meaning c.rules c.folds) c.levelOf) s ↔
      b.row s ∈ found.map fun v => b.row (look v) := by
  have same : Aggregation.eval (meaning c.rules c.folds) c.levelOf = (c.has · = true) :=
    funext fun f => propext (accepted_answers_are_right h f).symm
  rw [same]
  exact exactly_right (List.all_eq_true.mp r _ hb) s

/-- None listed, none there: the constraint holds. -/
theorem constraint_holds {c : Claim} (h : c.accepts = true) (r : c.reported = true)
    (hb : (b, []) ∈ c.constraints) :
    ¬ ∃ s, b.Solved (Aggregation.eval (meaning c.rules c.folds) c.levelOf) s :=
  fun ⟨s, hs⟩ => nomatch (counterexamples_are_right h r hb s).mp hs

end Datalog.Checker
