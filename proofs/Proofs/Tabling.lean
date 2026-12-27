import Proofs.MagicSets
/-!
# Lesson 15: when no table can grow, every table is complete
-/

namespace Datalog.Tabling
open MagicSets

/-- The table space: which calls have a table, and what is in them. -/
structure Tables (F G : Type) where
  called : G → Prop
  answer : G → F → Prop

/-- The table made for the literal b of a rule, reached by way of `pre`,
    has the answer b. -/
def Found (C : Calls F G) (T : Tables F G) (r : Rule F) (g : G) (pre : List F) (b : F) : Prop :=
  T.called (C.next r g pre b) ∧ T.answer (C.next r g pre b) b

/-- **Completion**: there is no work left for any call that has a table. -/
structure Finished (P : Program F) (C : Calls F G) (T : Tables F G) : Prop where
  /-- a rule that got as far as the literal b has called it -/
  calls : ∀ r g pre b post, P r → T.called g → C.covers g r.head →
    r.body = pre ++ b :: post →
    (∀ p c q, pre = p ++ c :: q → Found C T r g p c) → T.called (C.next r g pre b)
  /-- a rule that got to the end has put its head in the table -/
  answers : ∀ r g, P r → T.called g → C.covers g r.head →
    (∀ p c q, r.body = p ++ c :: q → Found C T r g p c) → T.answer g r.head

/-- Then each table has **every** true answer to its call, whatever order
    the work was done in, and left recursion or not. -/
theorem complete {P : Program F} {C : Calls F G} {T : Tables F G}
    (done : Finished P C T) :
    ∀ f, Holds P f → ∀ g, T.called g → C.covers g f → T.answer g f := by
  intro f h
  induction h with
  | rule r hr _ ih =>
    intro g hg cov
    -- walk along the body: every literal was called, so it was found
    have walk : ∀ post pre, r.body = pre ++ post →
        (∀ p c q, pre = p ++ c :: q → Found C T r g p c) →
        ∀ p c q, r.body = p ++ c :: q → Found C T r g p c := by
      intro post
      induction post with
      | nil => intro pre e h; simpa [e] using h
      | cons b post step =>
        intro pre e h
        have called := done.calls r g pre b post hr hg cov e h
        have found : Found C T r g pre b :=
          ⟨called, ih b (by simp [e]) _ called (C.next_covers ..)⟩
        refine step (pre ++ [b]) (by simp [e]) fun p c q e' => ?_
        rcases List.eq_nil_or_concat q with rfl | ⟨q, d, rfl⟩
        · have ⟨e₁, e₂⟩ := List.append_inj' e' rfl
          cases e₂; exact e₁ ▸ found
        · have : pre ++ [b] = (p ++ c :: q) ++ [d] := by simpa using e'
          exact h p c q (List.append_inj' this rfl).1
    exact done.answers r g hr hg cov
      (walk r.body [] rfl fun p c q e => by simp at e)

/-- So `not` may be read off a finished table: an answer that is not
    there is not true.  (`sound`: only derived answers were ever put in.) -/
theorem not_is_safe {P : Program F} {C : Calls F G} {T : Tables F G}
    (done : Finished P C T) (sound : ∀ g f, T.answer g f → Holds P f)
    (hg : T.called g) (cov : C.covers g f) : ¬ T.answer g f ↔ ¬ Holds P f :=
  not_congr ⟨sound g f, fun h => complete done f h g hg cov⟩

end Datalog.Tabling
