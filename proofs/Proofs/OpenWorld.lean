import Proofs.Basic
/-!
# Lesson 4: what the rules say, and what they are silent about

The open world asks what is true in *every* model of the rules.
-/

namespace Datalog.OpenWorld

/-- A derived fact is true in every model, and only derived facts are:
    for "yes", the two worlds agree. -/
theorem yes_agrees (P : Program F) (f : F) :
    Holds P f ↔ ∀ M, Model P M → M f :=
  ⟨fun h _ hM => holds_least hM f h, fun h => h _ (holds_model P)⟩

/-- If a fact is not derived, some model has it and some model does not.
    The rules are silent.  The closed world reads the silence as "no". -/
theorem silence {P : Program F} {f : F} (h : ¬ Holds P f) :
    (∃ M, Model P M ∧ M f) ∧ (∃ M, Model P M ∧ ¬ M f) :=
  ⟨⟨fun _ => True, fun _ _ _ => trivial, trivial⟩, ⟨Holds P, holds_model P, h⟩⟩

/-- So rules without `not` never entail that anything is false. -/
theorem nothing_is_denied (P : Program F) (f : F) :
    ¬ ∀ M, Model P M → ¬ M f :=
  fun h => h (fun _ => True) (fun _ _ _ => trivial) trivial

end Datalog.OpenWorld
