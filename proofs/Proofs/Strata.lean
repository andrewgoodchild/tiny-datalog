import Proofs.Fixpoint
/-!
# Lesson 3: every program the engine accepts finishes

`datalog_terminates` (lesson 2) is about rules with positive literals
only.  Here are the other three things a body or a head may hold: `not`,
comparisons, and aggregates (lesson 13).  All are answered from strata
that are finished, and that is why none of them does any harm.
-/

namespace Datalog.Strata
open Fixpoint SafeRules

/-- A rule, and a `test` its variables must pass besides: every `not`
    and every comparison of the body.  A `not` looks in `done`, the facts
    of the strata below. -/
structure Guarded (C : Type) where
  rule : VRule C
  test : (done : DB (Fact C)) → (String → C) → Prop

/-- One stratum: its rules, and what its aggregates make of the facts
    below.  They may make new values, a sum for one, but there is one
    fact for each group, so what they give is a list. -/
structure Stratum (C : Type) where
  rules : List (Guarded C)
  folds : (done : List (Fact C)) → List (Fact C)

/-- The ground rules a stratum runs, once the facts below are `done`. -/
def Stratum.program (s : Stratum C) (done : List (Fact C)) : Program (Fact C) :=
  fun g => (g.body = [] ∧ g.head ∈ done ++ s.folds done) ∨
    ∃ r ∈ s.rules, ∃ v : String → C, r.test (· ∈ done) v ∧
      g = ⟨r.rule.head.fill v, r.rule.body.map (Atom.fill v)⟩

/-- Every value written in the facts below, in what the aggregates made
    of them, or in the rules. -/
def Stratum.values (s : Stratum C) (done : List (Fact C)) : List C :=
  (done ++ s.folds done).flatMap (·.2) ++ programConsts (s.rules.map (·.rule))

/-- Lesson 1's argument, one stratum up: a test only ever turns a rule
    away, so the rules still make no new values. -/
theorem values_known {s : Stratum C} (safe : ∀ r ∈ s.rules, Safe r.rule) :
    ∀ f, Holds (s.program done) f → ∀ c ∈ f.2, c ∈ s.values done := by
  intro f h
  induction h with
  | rule g hg _ ih =>
    intro c hc
    cases hg with
    | inl h =>
      exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨g.head, h.2, hc⟩)
    | inr h =>
      obtain ⟨r, hr, v, _, rfl⟩ := h
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hc
      cases t with
      | const c =>
        exact List.mem_append_right _ (List.mem_flatMap.mpr
          ⟨r.rule, List.mem_map.mpr ⟨r, hr, rfl⟩, List.mem_append_left _ (mem_consts ht)⟩)
      | var x =>
        obtain ⟨a, ha, hx⟩ := safe r hr x ht
        exact ih (a.fill v) (List.mem_map.mpr ⟨a, ha, rfl⟩) _
          (List.mem_map.mpr ⟨.var x, hx, rfl⟩)

open Classical in
/-- **One stratum finishes**, and hands on a finite list of facts. -/
theorem stratum_finishes (s : Stratum C) (safe : ∀ r ∈ s.rules, Safe r.rule)
    (done : List (Fact C)) :
    ∃ n, ∃ out : List (Fact C), ∀ f,
      (naive (s.program done) n f ↔ Holds (s.program done) f) ∧
      (f ∈ out ↔ Holds (s.program done) f) := by
  -- the facts there could be: those handed in, and every head filled
  -- with known values
  let U : List (Fact C) := (done ++ s.folds done) ++ s.rules.flatMap fun r =>
    (tuples (s.values done) r.rule.head.args.length).map (r.rule.head.pred, ·)
  have hU : ∀ f, Holds (s.program done) f → f ∈ U := by
    intro f h
    have vals := values_known safe f h
    cases h with
    | rule g hg _ =>
      cases hg with
      | inl h => exact List.mem_append_left _ h.2
      | inr h =>
        obtain ⟨r, hr, v, _, rfl⟩ := h
        refine List.mem_append_right _ (List.mem_flatMap.mpr
          ⟨r, hr, List.mem_map.mpr ⟨_, ?_, rfl⟩⟩)
        simpa [Atom.fill] using mem_tuples vals
  obtain ⟨n, _, h⟩ := stops U hU
  refine ⟨n, U.filter fun f => decide (Holds (s.program done) f), fun f => ⟨(h f).symm, ?_⟩⟩
  simp only [List.mem_filter, decide_eq_true_eq]
  exact ⟨fun h => h.2, fun h => ⟨hU f h, h⟩⟩

/-- Evaluation, a stratum at a time.  Each stops after some number of
    rounds, with a finite list of facts, and the next starts from it. -/
def Finishes : List (Stratum C) → List (Fact C) → Prop
  | [], _ => True
  | s :: rest, done => ∃ n, ∃ out : List (Fact C),
      (∀ f, (naive (s.program done) n f ↔ Holds (s.program done) f) ∧
        (f ∈ out ↔ Holds (s.program done) f)) ∧ Finishes rest out

/-- **Every stratified program finishes**, with `not`, comparisons and
    aggregates in it. -/
theorem stratified_terminates (P : List (Stratum C))
    (safe : ∀ s ∈ P, ∀ r ∈ s.rules, Safe r.rule) :
    ∀ facts, Finishes P facts := by
  induction P with
  | nil => exact fun _ => trivial
  | cons s rest ih =>
    intro facts
    obtain ⟨n, out, h⟩ := stratum_finishes s (safe s (.head _)) facts
    exact ⟨n, out, h, ih (fun t ht => safe t (.tail _ ht)) out⟩

end Datalog.Strata
