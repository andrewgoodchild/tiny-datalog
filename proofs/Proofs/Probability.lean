import Proofs.Basic
/-!
# Lesson 9: the probability of a derived fact

A **world** is a set of facts that turned out true.  Worlds have
weights, and a fact's weight is the total of the worlds that derive it.
Weights are natural numbers here; divide by the total for probabilities.
-/

namespace Datalog.Probability

open Classical in
noncomputable def weight (worlds : List (Nat × W)) (E : W → Prop) : Nat :=
  ((worlds.filter fun w => decide (E w.2)).map (·.1)).sum

/-- **The best route's weight is at most the exact one**: every world
    that has the whole route derives the fact. -/
theorem best_route_le (worlds : List (Nat × W)) {Route Fact : W → Prop}
    (h : ∀ w, Route w → Fact w) : weight worlds Route ≤ weight worlds Fact := by
  induction worlds with
  | nil => exact Nat.le_refl _
  | cons w ws ih =>
    simp only [weight, List.filter_cons] at ih ⊢
    by_cases r : Route w.2
    · simp only [r, h _ r, decide_true, ite_true, List.map_cons, List.sum_cons]; omega
    · by_cases f : Fact w.2 <;> simp [r, f] <;> omega

/-- The four worlds of two fair coins, each as likely as the others. -/
def coins : List (Bool × Bool) :=
  [(false, false), (false, true), (true, false), (true, true)]
def outOf4 (E : Bool × Bool → Bool) : Nat := coins.countP E

/-- **No formula gives the probability of "one or the other"** from the
    probabilities of the two, because it depends on how they overlap. -/
theorem no_formula_for_or :
    ¬ ∃ g : Nat → Nat → Nat, ∀ A B : Bool × Bool → Bool,
      outOf4 (fun w => A w || B w) = g (outOf4 A) (outOf4 B) := by
  intro ⟨g, h⟩
  -- the first coin or itself: 2 of 4.  The first or the second: 3 of 4.
  have one := h (·.1) (·.1)
  have two := h (·.1) (·.2)
  have e1 : outOf4 (·.1) = 2 := by decide
  have e2 : outOf4 (·.2) = 2 := by decide
  rw [e1, e2] at two
  rw [e1] at one
  exact absurd (one.trans two.symm) (by decide)

/-- The rules with the facts of a world added. -/
def given (P : Program F) (w : DB F) : Program F :=
  fun r => P r ∨ (r.body = [] ∧ w r.head)

/-- **Witness sets are enough.**  A world derives a fact exactly when it
    has all of some finite set that derives it. -/
theorem witnesses_suffice (P : Program F) (w : DB F) (f : F) :
    Holds (given P w) f ↔
      ∃ W : List F, (∀ a ∈ W, w a) ∧ Holds (given P (· ∈ W)) f := by
  constructor
  · intro h
    induction h with
    | rule r hr _ ih =>
      cases hr with
      | inr hr =>
        exact ⟨[r.head], fun a ha => by cases List.mem_singleton.mp ha; exact hr.2,
          .rule r (.inr ⟨hr.1, .head _⟩) (by simp [hr.1])⟩
      | inl hr =>
        -- put together one witness set for the whole body
        have all : ∀ l : List F, (∀ b ∈ l, ∃ W : List F, (∀ a ∈ W, w a) ∧
              Holds (given P (· ∈ W)) b) →
            ∃ W : List F, (∀ a ∈ W, w a) ∧ ∀ b ∈ l, Holds (given P (· ∈ W)) b := by
          intro l
          induction l with
          | nil => exact fun _ => ⟨[], fun _ h => (nomatch h), fun _ h => (nomatch h)⟩
          | cons b l step =>
            intro h
            obtain ⟨V, hV, hb⟩ := h b (.head _)
            obtain ⟨W, hW, hl⟩ := step fun c hc => h c (.tail _ hc)
            have grow : ∀ {U : List F}, (∀ a ∈ U, a ∈ V ++ W) →
                ∀ c, Holds (given P (· ∈ U)) c → Holds (given P (· ∈ V ++ W)) c :=
              fun hU => Holds.mono fun s hs => hs.imp id fun hs => ⟨hs.1, hU _ hs.2⟩
            refine ⟨V ++ W, fun a ha => (List.mem_append.mp ha).elim (hV a) (hW a), ?_⟩
            intro c hc
            cases hc with
            | head => exact grow (fun _ => List.mem_append_left _) _ hb
            | tail _ hc => exact grow (fun _ => List.mem_append_right _) _ (hl c hc)
        obtain ⟨W, hW, hb⟩ := all r.body ih
        exact ⟨W, hW, .rule r (.inl hr) hb⟩
  · intro ⟨W, hW, h⟩
    exact Holds.mono (fun r hr => hr.imp id fun hr => ⟨hr.1, hW _ hr.2⟩) f h

end Datalog.Probability
