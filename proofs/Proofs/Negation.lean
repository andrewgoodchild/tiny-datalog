import Proofs.Fixpoint
/-!
# Lesson 3: stratified negation has one meaning
-/

namespace Datalog

/-- `head :- pos, not neg.` -/
structure NRule (F : Type) where
  head : F
  pos : List F
  neg : List F

abbrev NProgram (F : Type) := NRule F → Prop

/-- The reduct (lesson 5): answer every `not f` by looking f up in `M`.
    Rules that fail are dropped, and what is left has no `not` in it. -/
def reduct (P : NProgram F) (M : DB F) : Program F :=
  fun g => ∃ r, P r ∧ g = ⟨r.head, r.pos⟩ ∧ ∀ a ∈ r.neg, ¬ M a

/-- `M` is stable if assuming it gives it back. -/
def Stable (P : NProgram F) (M : DB F) : Prop :=
  ∀ f, M f ↔ Holds (reduct P M) f

namespace Negation

/-- What `stratify` checks.  `level` gives a fact its predicate's
    stratum; under `not`, the stratum must be strictly lower. -/
structure Stratified (P : NProgram F) (level : F → Nat) : Prop where
  pos : ∀ r, P r → ∀ a ∈ r.pos, level a ≤ level r.head
  neg : ∀ r, P r → ∀ a ∈ r.neg, level a < level r.head

/-- A fact depends only on negations from strictly lower strata. -/
theorem lower {P : NProgram F} (h : Stratified P level) {M N : DB F} {f : F}
    (d : Holds (reduct P M) f) :
    (∀ g, level g < level f → (M g ↔ N g)) → Holds (reduct P N) f := by
  induction d with
  | rule g hg _ ih =>
    obtain ⟨r, hr, rfl, hn⟩ := hg
    intro same
    refine .rule ⟨r.head, r.pos⟩ ⟨r, hr, rfl, fun a ha n => ?_⟩ fun b hb => ih b hb fun g hg => ?_
    · exact hn a ha ((same a (h.neg r hr a ha)).mpr n)
    · exact same g (Nat.lt_of_lt_of_le hg (h.pos r hr b hb))

/-- A stratified program has at most one stable model. -/
theorem stable_unique {P : NProgram F} (h : Stratified P level) {M N : DB F}
    (hM : Stable P M) (hN : Stable P N) : ∀ f, M f ↔ N f := by
  have key : ∀ n, ∀ f, level f < n → (M f ↔ N f) := by
    intro n
    induction n with
    | zero => exact fun f hf => absurd hf (Nat.not_lt_zero _)
    | succ n ih =>
      intro f hf
      have low : ∀ g, level g < level f → (M g ↔ N g) :=
        fun g hg => ih g (Nat.lt_of_lt_of_le hg (Nat.le_of_lt_succ hf))
      rw [hM f, hN f]
      exact ⟨fun d => lower h d low, fun d => lower h d fun g hg => (low g hg).symm⟩
  exact fun f => key _ f (Nat.lt_succ_self _)

/-- The engine: finish the strata below, then run the rules, answering
    `not` from what is finished. -/
def upTo (P : NProgram F) (level : F → Nat) : Nat → DB F
  | 0 => fun _ => False
  | n+1 => fun f => level f ≤ n ∧ Holds (reduct P (upTo P level n)) f

def eval (P : NProgram F) (level : F → Nat) : DB F :=
  fun f => upTo P level (level f + 1) f

/-- What it computes is a stable model. -/
theorem eval_stable {P : NProgram F} (h : Stratified P level) :
    Stable P (eval P level) := by
  have key : ∀ n, ∀ m, m ≤ n → ∀ f, level f < m →
      (upTo P level m f ↔ Holds (reduct P (eval P level)) f) := by
    intro n
    induction n with
    | zero => intro m hm f hf; omega
    | succ n ih =>
      intro m hm f hf
      cases m with
      | zero => omega
      | succ m =>
        have low : ∀ g, level g < level f →
            (upTo P level m g ↔ eval P level g) := fun g hg => by
          rw [ih m (by omega) g (by omega)]
          exact (ih (level g + 1) (by omega) g (by omega)).symm
        exact ⟨fun d => lower h d.2 low,
          fun d => ⟨by omega, lower h d fun g hg => (low g hg).symm⟩⟩
  exact fun f => key _ _ (Nat.le_refl _) f (Nat.lt_succ_self _)

/-- **Which stratification the engine picks makes no difference.** -/
theorem any_stratification {P : NProgram F} (h₁ : Stratified P l₁)
    (h₂ : Stratified P l₂) : ∀ f, eval P l₁ f ↔ eval P l₂ f :=
  stable_unique h₁ (eval_stable h₁) (eval_stable h₂)

end Datalog.Negation
