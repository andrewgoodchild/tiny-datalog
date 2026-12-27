import Proofs.Fixpoint
/-!
# Lesson 14: what `+` costs
-/

namespace Datalog.Arithmetic
open Fixpoint

/-- `num(0).   num(X + 1) :- num(X).`  The fact num(n) is just n. -/
def counter : Program Nat := fun r => r = ⟨0, []⟩ ∨ ∃ n, r = ⟨n+1, [n]⟩

theorem all_numbers (n : Nat) : Holds counter n := by
  induction n with
  | zero => exact .rule ⟨0, []⟩ (.inl rfl) fun _ h => nomatch h
  | succ n ih =>
    exact .rule ⟨n+1, [n]⟩ (.inr ⟨n, rfl⟩) fun b hb => by
      cases List.mem_singleton.mp hb; exact ih

/-- After n rounds, exactly the numbers below n are known. -/
theorem round_by_round (n f : Nat) : naive counter n f ↔ f < n := by
  induction n generalizing f with
  | zero => exact ⟨fun h => h.elim, fun h => absurd h (Nat.not_lt_zero _)⟩
  | succ n ih =>
    simp only [naive, ih]
    constructor
    · rintro (h | ⟨r, (rfl | ⟨m, rfl⟩), rfl, hb⟩)
      · omega
      · exact Nat.zero_lt_succ _
      · exact Nat.succ_lt_succ (hb m (.head _))
    · intro h
      cases f with
      | zero => exact .inr ⟨_, .inl rfl, rfl, fun _ h => nomatch h⟩
      | succ f => exact .inr ⟨_, .inr ⟨f, rfl⟩, rfl, fun b hb => by
          cases List.mem_singleton.mp hb; omega⟩

/-- **So no round is the last.** -/
theorem never_finishes (n : Nat) : ¬ ∀ f, Holds counter f ↔ naive counter n f :=
  fun h => absurd ((round_by_round n n).mp ((h n).mp (all_numbers n))) (Nat.lt_irrefl _)

/-- `num(X + 1) :- num(X), X < limit.`  A limit brings the end back. -/
def limited (limit : Nat) : Program Nat :=
  fun r => r = ⟨0, []⟩ ∨ ∃ n, n < limit ∧ r = ⟨n+1, [n]⟩

theorem limited_finishes (limit : Nat) :
    ∃ n, n ≤ limit + 1 ∧ ∀ f, Holds (limited limit) f ↔ naive (limited limit) n f := by
  have small : ∀ f, Holds (limited limit) f → f ∈ List.range (limit + 1) := by
    refine holds_least fun r hr _ => ?_
    rcases hr with rfl | ⟨n, hn, rfl⟩
    · exact List.mem_range.mpr (Nat.zero_lt_succ _)
    · exact List.mem_range.mpr (Nat.succ_lt_succ hn)
  simpa using stops _ small

end Datalog.Arithmetic
