import Proofs.Negation
import Proofs.Repair
import Std.Data.HashMap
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
accepted.
-/

namespace Datalog.Checker
open Std (HashMap)

/-! ## What a program is, and what it means -/

/-- A number, as a fraction in lowest terms (`Main.lean` sees to that, and
    every float is one exactly), or a string. -/
inductive Value where
  | num (n : Int) (d : Nat)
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
  | .lt, .num n d, .num m e => n * e < m * d
  | .le, .num n d, .num m e => n * e ≤ m * d
  | .lt, .str a, .str b => a < b
  | .le, .str a, .str b => ¬ b < a
  | _, _, _ => false

/-- `head :- pos, not neg, compare.`  A fact is a rule with no body. -/
structure CRule where
  head : Atom Value
  pos : List (Atom Value)
  neg : List (Atom Value)
  compare : List (Op × Term Value × Term Value)

def CRule.passes (r : CRule) (s : String → Value) : Bool :=
  r.compare.all fun (op, a, b) => op.holds (a.fill s) (b.fill s)

/-- The ground rules a program stands for: each rule, with every way of
    filling in its variables that the comparisons allow. -/
def meaning (P : List CRule) : NProgram (Fact Value) :=
  fun g => ∃ r ∈ P, ∃ s : String → Value, r.passes s = true ∧
    g = ⟨r.head.fill s, r.pos.map (Atom.fill s), r.neg.map (Atom.fill s)⟩

/-! ## The checker -/

abbrev Values := List (String × Value)

def look (vals : Values) (x : String) : Value := (vals.lookup x).getD default

/-- Why a fact is an answer: rule number `rule`, with `vals` for its
    variables.  `age` is the fact's place in the order of the proofs. -/
structure Why where
  age : Nat
  rule : Nat
  vals : Values

structure Claim where
  rules : List CRule
  level : HashMap String Nat
  answers : HashMap (Fact Value) Why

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

def varsOf (args : List (Term Value)) : List String :=
  args.filterMap fun | .var x => some x | .const _ => none

/-- Every variable of the head, of a `not` and of a comparison is in a
    positive literal. -/
def CRule.safe (r : CRule) : Bool :=
  let bound := r.pos.flatMap (varsOf ·.args)
  (varsOf r.head.args ++ r.neg.flatMap (varsOf ·.args) ++
    r.compare.flatMap fun (_, a, b) => varsOf [a, b]).all bound.contains

/-- Does the rule give nothing that is not an answer already? -/
def Claim.closed (c : Claim) (ix : Index) (r : CRule) : Bool :=
  r.safe && everyMatch ix (fun vals =>
    let s := look vals
    !r.passes s || r.neg.any (fun a => c.has (a.fill s)) || c.has (r.head.fill s)) r.pos []

def Claim.levelOf (c : Claim) (f : Fact Value) : Nat := c.level.getD f.1 0

/-- Negation looks only at lower strata. -/
def Claim.stratified (c : Claim) : Bool :=
  c.rules.all fun r =>
    let here := c.level.getD r.head.pred 0
    r.pos.all (fun a => decide (c.level.getD a.pred 0 ≤ here)) &&
      r.neg.all fun a => decide (c.level.getD a.pred 0 < here)

/-- The first complaint, if there is one. -/
def Claim.unsupported (c : Claim) : Option (Fact Value) :=
  let rules := c.rules.toArray
  (c.answers.toList.find? fun (f, w) => !c.supported rules f w).map (·.1)

def Claim.unfinished (c : Claim) : Option CRule :=
  let ix := index (c.answers.toList.map (·.1))
  c.rules.find? fun r => !c.closed ix r

/-- The answers give themselves back: a stable model (lesson 5). -/
def Claim.consistent (c : Claim) : Bool :=
  c.unsupported.isNone && c.unfinished.isNone

def Claim.accepts (c : Claim) : Bool := c.stratified && c.consistent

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
    `ok` was asked about it. -/
theorem everyMatch_finds {facts : List (Fact Value)} {ok : Values → Bool}
    {s : String → Value} : ∀ (body : List (Atom Value)) (vals : Values), Agrees vals s →
    (∀ a ∈ body, a.fill s ∈ facts) → everyMatch (index facts) ok body vals = true →
    ∃ more, ok more = true ∧ Agrees more s ∧
      (∀ x, (vals.lookup x).isSome → (more.lookup x).isSome) ∧
      ∀ a ∈ body, ∀ x, .var x ∈ a.args → (more.lookup x).isSome := by
  intro body
  induction body with
  | nil => intro vals h _ e; exact ⟨vals, e, h, fun _ h => h, fun _ h => nomatch h⟩
  | cons a rest ih =>
    intro vals h hf e
    obtain ⟨more, e', ag, up, all⟩ := fit_finds a.args vals h
    have := List.all_eq_true.mp e _ (index_finds h a (hf a (.head _)))
    rw [e'] at this
    obtain ⟨last, hok, ag', up', all'⟩ := ih more ag (fun b hb => hf b (.tail _ hb)) this
    refine ⟨last, hok, ag', fun x hx => up' x (up x hx), fun b hb x hx => ?_⟩
    cases hb with
    | head => exact up' x (all x hx)
    | tail _ hb => exact all' b hb x hx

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

theorem closed_right {c : Claim} {r : CRule}
    (h : c.closed (index (c.answers.toList.map (·.1))) r = true) {s : String → Value}
    (pass : r.passes s = true) (pos : ∀ a ∈ r.pos, c.has (a.fill s) = true)
    (neg : ∀ a ∈ r.neg, ¬ c.has (a.fill s) = true) : c.has (r.head.fill s) = true := by
  unfold Claim.closed at h
  rw [Bool.and_eq_true] at h
  obtain ⟨safe, h⟩ := h
  obtain ⟨vals, ok, ag, _, all⟩ := everyMatch_finds (s := s) r.pos []
    (fun _ _ h => nomatch h) (fun a ha => mem_facts.mpr (pos a ha)) h
  -- the values found are those of `s`, for every variable of the rule
  have same : ∀ x, x ∈ varsOf r.head.args ++ r.neg.flatMap (varsOf ·.args) ++
      r.compare.flatMap (fun (_, a, b) => varsOf [a, b]) → look vals x = s x := by
    intro x hx
    have := List.all_eq_true.mp safe x hx
    obtain ⟨a, ha, hx⟩ := List.mem_flatMap.mp (List.contains_iff_mem.mp this)
    have := all a ha x (of_varsOf hx)
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp this
    rw [look, hv]; exact (ag x v hv).symm
  have head : r.head.fill (look vals) = r.head.fill s := by
    unfold Atom.fill
    rw [fill_same fun x hx => same x (List.mem_append_left _ (List.mem_append_left _ (mem_varsOf hx)))]
  have negs : ∀ a ∈ r.neg, a.fill (look vals) = a.fill s := fun a ha => by
    unfold Atom.fill
    rw [fill_same fun x hx => same x (List.mem_append_left _ (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨a, ha, mem_varsOf hx⟩)))]
  have passes : r.passes (look vals) = true := by
    refine List.all_eq_true.mpr fun ⟨op, a, b⟩ hc => ?_
    have := List.all_eq_true.mp pass _ hc
    have e := fill_same (args := [a, b]) (s := look vals) (t := s) fun x hx =>
      same x (List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, hc, mem_varsOf hx⟩))
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at e
    simp only [e.1, e.2]; exact this
  simp only [passes, Bool.not_true, Bool.false_or, Bool.or_eq_true, List.any_eq_true] at ok
  cases ok with
  | inl ok => obtain ⟨a, ha, h⟩ := ok; exact absurd (negs a ha ▸ h) (neg a ha)
  | inr ok => exact head ▸ ok

/-- **Consistent answers are a stable model** of the program, stratified
    or not. -/
theorem consistent_stable {c : Claim} (h : c.consistent = true) :
    Stable (meaning c.rules) (c.has · = true) := by
  unfold Claim.consistent at h
  rw [Bool.and_eq_true, Option.isNone_iff_eq_none, Option.isNone_iff_eq_none] at h
  obtain ⟨sup, fin⟩ := h
  simp only [Claim.unsupported, Option.map_eq_none_iff, List.find?_eq_none] at sup
  simp only [Claim.unfinished, List.find?_eq_none] at fin
  intro f
  constructor
  · -- each has older support, so each holds: lesson 30's theorem
    refine Repair.kept_hold (Kept := (c.has · = true)) (age := fun f => (c.answers[f]?).elim 0 (·.age)) ?_ f
    intro f hf
    rw [Claim.has, HashMap.contains_eq_isSome_getElem?, Option.isSome_iff_exists] at hf
    obtain ⟨w, hw⟩ := hf
    have := sup (f, w) (HashMap.mem_toList_iff_getElem?_eq_some.mpr hw)
    simp only [Bool.not_eq_true', Bool.not_eq_false, Claim.supported] at this
    split at this
    · cases this
    · rename_i r hr
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true'] at this
      obtain ⟨⟨⟨head, pass⟩, neg⟩, pos⟩ := this
      have hr : r ∈ c.rules := by
        rw [List.getElem?_toArray] at hr; exact List.mem_of_getElem? hr
      refine ⟨⟨r.head.fill (look w.vals), r.pos.map (Atom.fill (look w.vals))⟩,
        ⟨_, ⟨r, hr, _, pass, rfl⟩, rfl, ?_⟩, head, ?_⟩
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
    rintro g ⟨_, ⟨r, hr, s, pass, rfl⟩, rfl, neg⟩ pos
    have := fin r hr
    simp only [Bool.not_eq_true', Bool.not_eq_false] at this
    exact closed_right this pass (fun a ha => pos _ (List.mem_map.mpr ⟨a, ha, rfl⟩))
      (fun a ha => neg _ (List.mem_map.mpr ⟨a, ha, rfl⟩))

/-- **Accepted answers are right**: they are what evaluating the program,
    a stratum at a time, would give.  Nothing is missing and nothing is
    there that should not be. -/
theorem accepted_answers_are_right {c : Claim} (h : c.accepts = true) :
    ∀ f, c.has f = true ↔ Negation.eval (meaning c.rules) c.levelOf f := by
  rw [Claim.accepts, Bool.and_eq_true] at h
  have strat : Negation.Stratified (meaning c.rules) c.levelOf := by
    have := List.all_eq_true.mp h.1
    constructor <;> rintro _ ⟨r, hr, s, _, rfl⟩ a ha <;>
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha <;>
      have := this r hr <;>
      simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at this
    · exact this.1 b hb
    · exact this.2 b hb
  exact Negation.stable_unique strat (consistent_stable h.2) (Negation.eval_stable strat)

end Datalog.Checker
