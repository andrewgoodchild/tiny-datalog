import Proofs.Negation
/-!
# Lesson 13: an aggregate is a negation in disguise
-/

namespace Datalog.Aggregation

inductive Fact
  | cost (n : Nat)
  | beaten (n : Nat)
  | least (n : Nat)

/-- `min`, written with `not`:

        beaten(N) :- cost(N), cost(M), M < N.
        least(N)  :- cost(N), not beaten(N).                          -/
def minimum (costs : Nat → Prop) : NProgram Fact := fun r =>
  (∃ n, costs n ∧ r = ⟨.cost n, [], []⟩) ∨
  (∃ n m, m < n ∧ r = ⟨.beaten n, [.cost n, .cost m], []⟩) ∨
  (∃ n, r = ⟨.least n, [.cost n], [.beaten n]⟩)

def level : Fact → Nat
  | .least _ => 1
  | _ => 0

/-- It is stratified, so by lesson 3 it has exactly one meaning. -/
theorem stratified (costs) : Negation.Stratified (minimum costs) level where
  pos := by
    rintro _ (⟨n, _, rfl⟩ | ⟨n, m, _, rfl⟩ | ⟨n, rfl⟩) a ha
    · cases ha
    · simp at ha; rcases ha with rfl | rfl <;> exact Nat.le_refl _
    · simp at ha; subst ha; exact Nat.zero_le _
  neg := by
    rintro _ (⟨n, _, rfl⟩ | ⟨n, m, _, rfl⟩ | ⟨n, rfl⟩) a ha
    · cases ha
    · cases ha
    · simp at ha; subst ha; exact Nat.zero_lt_one

/-- And the meaning is the minimum. -/
theorem means_minimum {costs : Nat → Prop} {M : DB Fact}
    (h : Stable (minimum costs) M) (n : Nat) :
    M (.least n) ↔ costs n ∧ ∀ m, costs m → n ≤ m := by
  have cost : ∀ n, M (.cost n) ↔ costs n := by
    intro n
    rw [h]
    constructor
    · intro d
      generalize e : Fact.cost n = f at d
      cases d with
      | rule g hg _ =>
        obtain ⟨r, (⟨k, hk, rfl⟩ | ⟨k, m, _, rfl⟩ | ⟨k, rfl⟩), rfl, _⟩ := hg
        · cases e; exact hk
        · cases e
        · cases e
    · exact fun hn => .rule ⟨Fact.cost n, []⟩ ⟨_, .inl ⟨n, hn, rfl⟩, rfl, fun _ h => nomatch h⟩
        fun _ h => nomatch h
  have beaten : ∀ n, M (.beaten n) ↔ costs n ∧ ∃ m, costs m ∧ m < n := by
    intro n
    rw [h]
    constructor
    · intro d
      generalize e : Fact.beaten n = f at d
      cases d with
      | rule g hg hb =>
        obtain ⟨r, (⟨k, hk, rfl⟩ | ⟨k, m, lt, rfl⟩ | ⟨k, rfl⟩), rfl, _⟩ := hg
        · cases e
        · cases e
          exact ⟨(cost n).mp ((h _).mpr (hb _ (by simp))),
            m, (cost m).mp ((h _).mpr (hb _ (by simp))), lt⟩
        · cases e
    · intro ⟨hn, m, hm, lt⟩
      refine .rule ⟨Fact.beaten n, [.cost n, .cost m]⟩
        ⟨_, .inr (.inl ⟨n, m, lt, rfl⟩), rfl, fun _ h => nomatch h⟩ fun b hb => ?_
      simp at hb
      rcases hb with rfl | rfl
      · exact (h _).mp ((cost _).mpr hn)
      · exact (h _).mp ((cost _).mpr hm)
  rw [h]
  constructor
  · intro d
    generalize e : Fact.least n = f at d
    cases d with
    | rule g hg hb =>
      obtain ⟨r, (⟨k, hk, rfl⟩ | ⟨k, m, _, rfl⟩ | ⟨k, rfl⟩), rfl, hn⟩ := hg
      · cases e
      · cases e
      · cases e
        have c := (cost n).mp ((h _).mpr (hb _ (by simp)))
        exact ⟨c, fun m hm => Nat.le_of_not_lt fun lt =>
          hn (.beaten n) (.head _) ((beaten n).mpr ⟨c, m, hm, lt⟩)⟩
  · intro ⟨hn, least⟩
    refine .rule ⟨Fact.least n, [.cost n]⟩ ⟨_, .inr (.inr ⟨n, rfl⟩), rfl, fun a ha => ?_⟩ fun b hb => ?_
    · simp at ha; subst ha
      intro b
      obtain ⟨_, m, hm, lt⟩ := (beaten n).mp b
      exact absurd (least m hm) (Nat.not_le_of_lt lt)
    · simp at hb; subst hb; exact (h _).mp ((cost _).mpr hn)

/-- One more fact can take an answer away, which no rule without `not`
    can do (`Holds.mono`).  That is why the group must be finished. -/
theorem more_facts_fewer_answers :
    ∃ few many : Nat → Prop, (∀ n, few n → many n) ∧
      ∀ M N, Stable (minimum few) M → Stable (minimum many) N →
        M (.least 5) ∧ ¬ N (.least 5) := by
  refine ⟨(· = 5), fun n => n = 5 ∨ n = 3, fun _ => .inl, fun M N hM hN => ⟨?_, ?_⟩⟩
  · exact (means_minimum hM 5).mpr ⟨rfl, fun m hm => by omega⟩
  · intro h
    have := ((means_minimum hN 5).mp h).2 3 (.inr rfl)
    omega

/-! ## Any aggregate, not only `min` -/

/-- A program whose rules may look at the finished answers, `M`, and
    depend on what they see: a `not`, a comparison with a total, a count.
    Once `M` has been looked at, the rules left are ordinary ones. -/
abbrev Reading (F : Type) := DB F → Program F

/-- `M` gives itself back: what `Stable` says when `not` is all there
    is to look at. -/
def Settled (P : Reading F) (M : DB F) : Prop :=
  ∀ f, M f ↔ Holds (P M) f

/-- Stratified: what a rule looks up in `M` is in lower strata, so
    changing `M` anywhere else leaves the rule as it was. -/
structure Stratified (P : Reading F) (level : F → Nat) : Prop where
  body : ∀ M r, P M r → ∀ a ∈ r.body, level a ≤ level r.head
  read : ∀ M N r, P M r → (∀ g, level g < level r.head → (M g ↔ N g)) → P N r

/-- `Negation.lower`, for anything that reads finished strata. -/
theorem lower {P : Reading F} {level : F → Nat} (h : Stratified P level) {M N : DB F} {f : F}
    (d : Holds (P M) f) :
    (∀ g, level g < level f → (M g ↔ N g)) → Holds (P N) f := by
  induction d with
  | rule r hr _ ih =>
    exact fun same => .rule r (h.read M N r hr same) fun b hb =>
      ih b hb fun g hg => same g (Nat.lt_of_lt_of_le hg (h.body M r hr b hb))

/-- **Aggregates leave a stratified program with one meaning**, whatever
    they work out, since all they read is settled first. -/
theorem one_meaning {P : Reading F} {level : F → Nat} (h : Stratified P level) {M N : DB F}
    (hM : Settled P M) (hN : Settled P N) : ∀ f, M f ↔ N f := by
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

/-- The engine: a stratum at a time, reading the ones below. -/
def upTo (P : Reading F) (level : F → Nat) : Nat → DB F
  | 0 => fun _ => False
  | n+1 => fun f => level f ≤ n ∧ Holds (P (upTo P level n)) f

def eval (P : Reading F) (level : F → Nat) : DB F :=
  fun f => upTo P level (level f + 1) f

/-- What it computes is that meaning. -/
theorem eval_settled {P : Reading F} {level : F → Nat} (h : Stratified P level) :
    Settled P (eval P level) := by
  have key : ∀ n, ∀ m, m ≤ n → ∀ f, level f < m →
      (upTo P level m f ↔ Holds (P (eval P level)) f) := by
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

end Datalog.Aggregation
