import Proofs.Basic
/-!
# Lesson 27: a wrong answer has a wrong rule under it
-/

namespace Datalog.Diagnosis

/-- **Somewhere in the derivation of a wrong answer, a rule goes from
    right premises to a wrong conclusion.**  `Intended` is what the
    author meant to be true. -/
theorem some_rule_is_wrong {P : Program F} {Intended : DB F} {f : F}
    (h : Holds P f) (wrong : ¬ Intended f) :
    ∃ r, P r ∧ (∀ b ∈ r.body, Holds P b ∧ Intended b) ∧ ¬ Intended r.head := by
  induction h with
  | rule r hr hb ih =>
    -- either every premise is right, and it is this rule, or go down
    by_cases ok : ∀ b ∈ r.body, Intended b
    · exact ⟨r, hr, fun b h => ⟨hb b h, ok b h⟩, wrong⟩
    · have ⟨b, h⟩ := Classical.not_forall.mp ok
      have ⟨hb', nb⟩ := Classical.not_imp.mp h
      exact ih b hb' nb

/-- A missing answer is not so kind.  With `p :- p.`, p can be missing
    though a rule seems to cover it: going down leads back to p. -/
theorem missing_can_hide : ∃ (P : Program Nat) (Intended : DB Nat) (f : Nat),
    Intended f ∧ ¬ Holds P f ∧
    ∀ g, Intended g → ∃ r, P r ∧ r.head = g ∧ ∀ b ∈ r.body, Intended b := by
  refine ⟨(· = ⟨0, [0]⟩), (· = 0), 0, rfl, ?_, ?_⟩
  · exact holds_least (M := fun _ => False) (fun r hr hb => by
      subst hr; exact hb 0 (.head _)) 0
  · rintro _ rfl
    exact ⟨_, rfl, rfl, fun b hb => List.mem_singleton.mp hb⟩

end Datalog.Diagnosis
