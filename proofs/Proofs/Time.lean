/-!
# Lesson 23: intervals, and one value at a time
-/

namespace Datalog.Time

/-- **Two comparisons are enough**: two half-open intervals share a
    moment exactly when each starts before the other ends. -/
theorem overlap {f₁ u₁ f₂ u₂ : Nat} (h₁ : f₁ < u₁) (h₂ : f₂ < u₂) :
    (∃ t, (f₁ ≤ t ∧ t < u₁) ∧ (f₂ ≤ t ∧ t < u₂)) ↔ f₁ < u₂ ∧ f₂ < u₁ :=
  ⟨fun ⟨t, _, _⟩ => by omega,
   -- the witness: the later of the two starts
   fun _ => ⟨max f₁ f₂, by omega, by omega⟩⟩

/-- `holds_at` for one subject and one functional relation: said by t,
    and no other value said since, up to and including t. -/
def HoldsAt (said : O → Nat → Prop) (o : O) (t : Nat) : Prop :=
  ∃ f, said o f ∧ f ≤ t ∧ ∀ o' u, said o' u → o' ≠ o → f < u → t < u

/-- **At most one value at a time**, if no two were said on one day. -/
theorem one_value {said : O → Nat → Prop}
    (days : ∀ o o' f, said o f → said o' f → o = o')
    (h : HoldsAt said o t) (h' : HoldsAt said o' t) : o = o' := by
  obtain ⟨f, s, le, last⟩ := h
  obtain ⟨f', s', le', last'⟩ := h'
  apply Classical.byContradiction
  intro ne
  -- whichever was said first, the other ended it, by t
  rcases Nat.lt_trichotomy f f' with lt | rfl | lt
  · have := last o' f' s' (Ne.symm ne) lt; omega
  · exact ne (days o o' f s s')
  · have := last' o f s ne lt; omega

/-- The condition is needed: said on one day, both hold. -/
theorem same_day (o o' : O) (d : Nat) :
    let said := fun x f => (x = o ∨ x = o') ∧ f = d
    HoldsAt said o d ∧ HoldsAt said o' d :=
  ⟨⟨d, ⟨.inl rfl, rfl⟩, Nat.le_refl _, fun _ _ h _ lt => by omega⟩,
   ⟨d, ⟨.inr rfl, rfl⟩, Nat.le_refl _, fun _ _ h _ lt => by omega⟩⟩

end Datalog.Time
