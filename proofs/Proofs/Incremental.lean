import Proofs.Basic
/-!
# Lesson 10: repairing the answers instead of recomputing them
-/

namespace Datalog.Incremental

/-- Carry on evaluating from what is already `known`. -/
def from_ (known : DB F) (P : Program F) : Program F :=
  fun r => P r ∨ (r.body = [] ∧ known r.head)

theorem from_known {P : Program F} {known : DB F} (h : ∀ f, known f → Holds P f) :
    ∀ f, Holds (from_ known P) f ↔ Holds P f := by
  refine fun f => ⟨holds_least (fun r hr hb => ?_) f, Holds.mono (fun _ => .inl) f⟩
  cases hr with
  | inl hr => exact .rule r hr hb
  | inr hr => exact h _ hr.2

/-- **Insertion.**  Starting from the old answers is as good as starting
    from nothing. -/
theorem insert {Old New : Program F} (h : ∀ r, Old r → New r) :
    ∀ f, Holds (from_ (Holds Old) New) f ↔ Holds New f :=
  from_known (Holds.mono h)

/-- The over-deletion of DRed: the deleted facts, and whatever a rule
    derived, in the old answers, from one of them. -/
inductive Over (Old New : Program F) : DB F
  | gone (r : Rule F) : Old r → ¬ New r → Over Old New r.head
  | through (r : Rule F) : Old r → (∀ a ∈ r.body, Holds Old a) →
      b ∈ r.body → Over Old New b → Over Old New r.head

/-- What was not over-deleted never needed anything that was deleted. -/
theorem survivor {Old New : Program F} {f : F} (h : Holds Old f) :
    ¬ Over Old New f → Holds New f := by
  induction h with
  | rule r hr old ih =>
    intro safe
    have kept : New r := Classical.byContradiction fun n => safe (.gone r hr n)
    exact .rule r kept fun b hb => ih b hb fun o => safe (.through r hr old hb o)

/-- **Delete and rederive.**  Over-delete, then carry on from what is
    left: the result is what recomputing would give. -/
theorem delete_and_rederive (Old New : Program F) :
    ∀ f, Holds (from_ (fun g => Holds Old g ∧ ¬ Over Old New g) New) f ↔ Holds New f :=
  from_known fun _ h => survivor h.1 h.2

end Datalog.Incremental
