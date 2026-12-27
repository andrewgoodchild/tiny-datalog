import Proofs.Basic
/-!
# Lesson 26: no learned constraint rules out a right answer
-/

namespace Datalog.Synthesis

/-- The background, and the candidate rules that are switched on. -/
def chosen (Base : Program F) (cand : Nat → Rule F) (on : Nat → Prop) : Program F :=
  fun r => Base r ∨ ∃ i, on i ∧ r = cand i

theorem more_rules {Base : Program F} {cand : Nat → Rule F} {on on' : Nat → Prop}
    (h : ∀ i, on i → on' i) :
    ∀ f, Holds (chosen Base cand on) f → Holds (chosen Base cand on') f :=
  Holds.mono fun _ hr => hr.imp id fun ⟨i, hi, e⟩ => ⟨i, h i hi, e⟩

/-- **Why.**  If the rules in `why` derive a wrong answer, every solution
    leaves one of them off. -/
theorem why_clause {Base : Program F} {cand : Nat → Rule F} {why : Nat → Prop} {bad : F}
    (h : Holds (chosen Base cand why) bad)
    (solution : Nat → Prop) (ok : ¬ Holds (chosen Base cand solution) bad) :
    ∃ i, why i ∧ ¬ solution i :=
  Classical.byContradiction fun n => ok (more_rules (fun i hi =>
    Classical.byContradiction fun off => n ⟨i, hi, off⟩) _ h)

/-- **Why not.**  If the rules in `tried` do not derive a right answer,
    every solution turns on one that is not among them. -/
theorem why_not_clause {Base : Program F} {cand : Nat → Rule F} {tried : Nat → Prop} {good : F}
    (h : ¬ Holds (chosen Base cand tried) good)
    (solution : Nat → Prop) (ok : Holds (chosen Base cand solution) good) :
    ∃ i, solution i ∧ ¬ tried i :=
  why_clause ok tried h

end Datalog.Synthesis
