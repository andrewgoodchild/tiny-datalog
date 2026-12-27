import Proofs.StableModels
/-!
# Lesson 20: which way a policy fails
-/

namespace Datalog.Authorization

/-- Lose a fact that rules use without `not`, and nobody gains access:
    the policy **fails closed**. -/
theorem lost_grant {P Q : Program F} (lost : ∀ r, Q r → P r) (f : F)
    (h : ¬ Holds P f) : ¬ Holds Q f :=
  fun q => h (Holds.mono lost f q)

/-- Lose a fact that rules use under `not`, and nobody loses access: the
    policy **fails open**.  `Full` is the complete revocation list and
    `Lost` is what arrived of it. -/
theorem lost_revocation {P : NProgram F} {Full Lost : DB F}
    (lost : ∀ f, Lost f → Full f) (f : F) (h : Holds (reduct P Full) f) :
    Holds (reduct P Lost) f :=
  StableModels.gamma_anti lost f h

/-- And someone may gain it: `allowed :- not suspended.` -/
theorem fails_open : ∃ (P : NProgram String) (Full Lost : DB String),
    (∀ f, Lost f → Full f) ∧ ¬ Holds (reduct P Full) "allowed" ∧
      Holds (reduct P Lost) "allowed" := by
  refine ⟨(· = StableModels.ifNot "allowed" "suspended"), (· = "suspended"),
    fun _ => False, fun _ h => h.elim, fun h => ?_, StableModels.ifNot_holds rfl id⟩
  obtain ⟨r, rfl, _, hn⟩ := StableModels.inv h
  exact hn _ (.head _) rfl

/-- A token allows a request if its first block does and every check of
    every block passes. -/
def authorized {Q : Type} (allow : Q → Prop) (checks : List (Q → Prop)) (q : Q) : Prop :=
  allow q ∧ ∀ c ∈ checks, c q

/-- **Attenuation**: appending a block never allows anything new. -/
theorem attenuation {Q : Type} (allow : Q → Prop) (checks more : List (Q → Prop)) (q : Q) :
    authorized allow (checks ++ more) q → authorized allow checks q :=
  fun ⟨a, h⟩ => ⟨a, fun c hc => h c (List.mem_append_left _ hc)⟩

end Datalog.Authorization
