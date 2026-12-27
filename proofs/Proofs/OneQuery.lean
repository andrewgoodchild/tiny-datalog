import Proofs.Basic
/-!
# Lesson 28: rewriting `path` so that one SQL query will do
-/

namespace Datalog.OneQuery

/-- The fact `path(x, y)` is the pair (x, y).
    `path(X, Z) :- edge(X, Y), path(Y, Z).` -/
def linear (edge : V → V → Prop) : Program (V × V) := fun r =>
  (∃ x y, edge x y ∧ r = ⟨(x, y), []⟩) ∨
  (∃ x y z, edge x y ∧ r = ⟨(x, z), [(y, z)]⟩)

/-- `path(X, Z) :- path(X, Y), path(Y, Z).` -/
def nonlinear (edge : V → V → Prop) : Program (V × V) := fun r =>
  (∃ x y, edge x y ∧ r = ⟨(x, y), []⟩) ∨
  (∃ x y z, r = ⟨(x, z), [(x, y), (y, z)]⟩)

/-- **The two find the same paths.** -/
theorem same_paths (edge : V → V → Prop) :
    ∀ f, Holds (linear edge) f ↔ Holds (nonlinear edge) f := by
  have base : ∀ {x y}, edge x y → Holds (linear edge) (x, y) := fun h =>
    .rule ⟨(_, _), []⟩ (.inl ⟨_, _, h, rfl⟩) fun _ h => nomatch h
  have step : ∀ {x y z}, edge x y → Holds (linear edge) (y, z) →
      Holds (linear edge) (x, z) := fun h k =>
    .rule ⟨(_, _), [(_, _)]⟩ (.inr ⟨_, _, _, h, rfl⟩) fun b hb => by
      cases List.mem_singleton.mp hb; exact k
  -- the work: a path and then a path is a path, one edge at a time
  have trans : ∀ f, Holds (linear edge) f → ∀ z, Holds (linear edge) (f.2, z) →
      Holds (linear edge) (f.1, z) := by
    intro f h
    induction h with
    | rule r hr _ ih =>
      rcases hr with ⟨x, y, e, rfl⟩ | ⟨x, y, w, e, rfl⟩
      · exact fun z k => step e k
      · exact fun z k => step e (ih _ (.head _) z k)
  refine fun f => ⟨holds_least (fun r hr hb => ?_) f, holds_least (fun r hr hb => ?_) f⟩
  · rcases hr with ⟨x, y, e, rfl⟩ | ⟨x, y, z, e, rfl⟩
    · exact .rule _ (.inl ⟨x, y, e, rfl⟩) fun _ h => nomatch h
    · refine .rule ⟨(x, z), [(x, y), (y, z)]⟩ (.inr ⟨x, y, z, rfl⟩) fun b hb' => ?_
      simp at hb'
      rcases hb' with rfl | rfl
      · exact .rule ⟨(x, y), []⟩ (.inl ⟨x, y, e, rfl⟩) fun _ h => nomatch h
      · exact hb _ (.head _)
  · rcases hr with ⟨x, y, e, rfl⟩ | ⟨x, y, z, rfl⟩
    · exact base e
    · exact trans (x, y) (hb _ (.head _)) z (hb _ (.tail _ (.head _)))

/-- What some databases do with the second rule: join only the last
    round's rows, on both sides. -/
def lossy (edge : V → V → Prop) : Nat → V × V → Prop
  | 0 => fun f => edge f.1 f.2
  | n+1 => fun f => ∃ y, lossy edge n (f.1, y) ∧ lossy edge n (y, f.2)

/-- On the chain 0 → 1 → 2 → ..., it finds only paths whose length is a
    power of two... -/
theorem powers_of_two (n : Nat) :
    ∀ f, lossy (fun x y => y = x + 1) n f → f.2 = f.1 + 2 ^ n := by
  induction n with
  | zero => exact fun _ h => h
  | succ n ih =>
    intro f ⟨y, a, b⟩
    have a := ih _ a
    have b := ih _ b
    simp only at a b
    rw [b, a, Nat.pow_succ]; omega

/-- ...so the path from 0 to 3 is **lost**, without a word. -/
theorem lost (n : Nat) : ¬ lossy (fun x y => y = x + 1) n (0, 3) := by
  intro h
  have h := powers_of_two n _ h
  cases n with
  | zero => simp at h
  | succ n => simp only [Nat.pow_succ] at h; omega

end Datalog.OneQuery
