import Proofs.Basic
/-!
# Lesson 1: a safe rule makes no new values

Safety says every variable of a rule's head occurs in its body.  Then
every value in every derived fact was written somewhere in the program.
-/

namespace Datalog.SafeRules

def consts : List (Term C) → List C
  | [] => []
  | .const c :: ts => c :: consts ts
  | .var _ :: ts => consts ts

/-- The constants written in a rule. -/
def ruleConsts (r : VRule C) : List C :=
  consts r.head.args ++ r.body.flatMap fun a => consts a.args

def programConsts (P : List (VRule C)) : List C := P.flatMap ruleConsts

def Safe (r : VRule C) : Prop :=
  ∀ x, Term.var x ∈ r.head.args → ∃ a ∈ r.body, Term.var x ∈ a.args

theorem mem_consts {ts : List (Term C)} (h : .const c ∈ ts) : c ∈ consts ts := by
  induction ts with
  | nil => cases h
  | cons t ts ih =>
    cases h with
    | head => exact .head _
    | tail _ h =>
      cases t with
      | const d => exact .tail _ (ih h)
      | var _ => exact ih h

/-- Every value of every derived fact is a constant of the program. -/
theorem nothing_from_nowhere {P : List (VRule C)} (safe : ∀ r ∈ P, Safe r) :
    ∀ f, Holds (ground P) f → ∀ c ∈ f.2, c ∈ programConsts P := by
  intro f h
  induction h with
  | rule g hg _ ih =>
    obtain ⟨r, hr, s, rfl⟩ := hg
    intro c hc
    -- the value fills some argument t of the head
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hc
    cases t with
    | const c =>
      exact List.mem_flatMap.mpr ⟨r, hr, List.mem_append_left _ (mem_consts ht)⟩
    | var x =>
      -- a variable: safety finds it in the body, where `ih` knows the value
      obtain ⟨a, ha, hx⟩ := safe r hr x ht
      exact ih (a.fill s) (List.mem_map.mpr ⟨a, ha, rfl⟩) _
        (List.mem_map.mpr ⟨.var x, hx, rfl⟩)

end Datalog.SafeRules
