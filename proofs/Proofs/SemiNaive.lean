import Proofs.Fixpoint
/-!
# Lesson 2: semi-naive evaluation finds naive's facts, round for round
-/

namespace Datalog.SemiNaive
open Fixpoint

/-- (everything known, what the last round added).  After the first
    round, a rule must use at least one fact the last round added. -/
def semi (P : Program F) : Nat → DB F × DB F
  | 0 => (fun f => ∃ r, P r ∧ r.head = f ∧ r.body = [],
          fun f => ∃ r, P r ∧ r.head = f ∧ r.body = [])
  | n+1 =>
    let (all, delta) := semi P n
    let new := fun f => ¬ all f ∧ ∃ r, P r ∧ r.head = f ∧
      (∀ b ∈ r.body, all b) ∧ ∃ b ∈ r.body, delta b
    (fun f => all f ∨ new f, new)

theorem semi_is_naive (P : Program F) (n : Nat) :
    (∀ f, (semi P n).1 f ↔ naive P (n+1) f) ∧
    (∀ f, (semi P n).2 f ↔ naive P (n+1) f ∧ ¬ naive P n f) := by
  induction n with
  | zero =>
    have e : ∀ f, (∃ r, P r ∧ r.head = f ∧ r.body = []) ↔ naive P 1 f := fun f => by
      constructor
      · intro ⟨r, p, h, b⟩; exact .inr ⟨r, p, h, by simp [b]⟩
      · intro h
        cases h with
        | inl h => exact h.elim
        | inr h =>
          obtain ⟨r, p, h, b⟩ := h
          exact ⟨r, p, h, List.eq_nil_iff_forall_not_mem.mpr fun a ha => b a ha⟩
    exact ⟨e, fun f => ⟨fun h => ⟨(e f).mp h, id⟩, fun h => (e f).mpr h.1⟩⟩
  | succ n ih =>
    obtain ⟨hall, hdelta⟩ := ih
    have new : ∀ f, (semi P (n+1)).2 f ↔ naive P (n+2) f ∧ ¬ naive P (n+1) f := fun f => by
      constructor
      · intro ⟨old, r, p, h, b, _⟩
        exact ⟨.inr ⟨r, p, h, fun a ha => (hall a).mp (b a ha)⟩, fun k => old ((hall f).mpr k)⟩
      · intro ⟨k, old⟩
        cases k with
        | inl k => exact absurd k old
        | inr k =>
          obtain ⟨r, p, h, b⟩ := k
          refine ⟨fun k => old ((hall f).mp k), r, p, h, fun a ha => (hall a).mpr (b a ha), ?_⟩
          -- the trick: were every body fact older, naive would have
          -- derived the head a round ago, and it would not be new
          apply Classical.byContradiction
          intro none
          refine old (.inr ⟨r, p, h, fun a ha => ?_⟩)
          apply Classical.byContradiction
          intro na
          exact none ⟨a, ha, (hdelta a).mpr ⟨b a ha, na⟩⟩
    refine ⟨fun f => ?_, new⟩
    constructor
    · intro h
      cases h with
      | inl h => exact .inl ((hall f).mp h)
      | inr h => exact ((new f).mp h).1
    · intro h
      by_cases o : naive P (n+1) f
      · exact .inl ((hall f).mpr o)
      · exact .inr ((new f).mpr ⟨h, o⟩)

end Datalog.SemiNaive
