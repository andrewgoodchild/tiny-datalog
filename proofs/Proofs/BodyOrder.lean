import Proofs.Basic
/-!
# Lesson 17: the order of a body changes the cost, not the answer
-/

namespace Datalog.BodyOrder

/-- Q has, for each rule of P, one with the same head and the same
    literals: in any order, and written any number of times. -/
def Reordered (P Q : Program F) : Prop :=
  ∀ r, P r → ∃ r', Q r' ∧ r'.head = r.head ∧ ∀ b, b ∈ r'.body ↔ b ∈ r.body

theorem same_answers {P Q : Program F} (h : Reordered P Q) (h' : Reordered Q P) :
    ∀ f, Holds P f ↔ Holds Q f := by
  have one : ∀ {P Q : Program F}, Reordered P Q → ∀ f, Holds P f → Holds Q f := by
    intro P Q h
    refine holds_least fun r hr hb => ?_
    obtain ⟨r', hr', e, same⟩ := h r hr
    exact e ▸ .rule r' hr' fun b hb' => hb b ((same b).mp hb')
  exact fun f => ⟨one h f, one h' f⟩

end Datalog.BodyOrder
