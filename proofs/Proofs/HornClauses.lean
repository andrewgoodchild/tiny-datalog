import Proofs.Basic
/-!
# Lesson 11: top-down and bottom-up prove the same facts
-/

namespace Datalog.HornClauses

/-- SLD resolution on ground goals: replace the first goal by the body
    of a clause for it, until no goals are left. -/
inductive Solve (P : Program F) : List F → Prop
  | done : Solve P []
  | step (r : Rule F) : P r → Solve P (r.body ++ gs) → Solve P (r.head :: gs)

/-- Goals solved one after the other are solved together. -/
theorem Solve.append {P : Program F} (h : Solve P as) (k : Solve P bs) :
    Solve P (as ++ bs) := by
  induction h with
  | done => exact k
  | step r hr _ ih => exact .step r hr (by simpa [List.append_assoc] using ih)

/-- **Resolution can prove exactly the facts bottom-up evaluation
    derives.** -/
theorem sld_iff (P : Program F) (gs : List F) :
    Solve P gs ↔ ∀ g ∈ gs, Holds P g := by
  constructor
  · intro h
    induction h with
    | done => exact fun _ h => nomatch h
    | step r hr _ ih =>
      intro g hg
      cases hg with
      | head => exact .rule r hr fun b hb => ih b (List.mem_append_left _ hb)
      | tail _ hg => exact ih g (List.mem_append_right _ hg)
  · have one : ∀ g, Holds P g → Solve P [g] := by
      intro g h
      induction h with
      | rule r hr _ ih =>
        refine .step r hr ?_
        rw [List.append_nil]
        have body : ∀ l : List _, (∀ b ∈ l, Solve P [b]) → Solve P l := by
          intro l
          induction l with
          | nil => exact fun _ => .done
          | cons b l step =>
            exact fun h => (h b (.head _)).append (step fun c hc => h c (.tail _ hc))
        exact body r.body ih
    intro h
    induction gs with
    | nil => exact .done
    | cons g gs ih =>
      exact (one g (h g (.head _))).append (ih fun x hx => h x (.tail _ hx))

/-- One step of the search: from these goals to those. -/
def Step (P : Program F) (before after : List F) : Prop :=
  ∃ r gs, P r ∧ before = r.head :: gs ∧ after = r.body ++ gs

/-- With `p :- p.` the goal p is false, and yet the search never fails:
    every step it can take leads back to the same goal. -/
theorem left_recursion (p : F) :
    ¬ Holds (· = ⟨p, [p]⟩) p ∧ ∀ gs, Step (· = ⟨p, [p]⟩) [p] gs ↔ gs = [p] := by
  constructor
  · exact holds_least (M := fun _ => False) (fun r hr hb => by
      subst hr; exact hb p (.head _)) p
  · intro gs
    constructor
    · rintro ⟨r, rest, rfl, e, rfl⟩
      cases e; rfl
    · rintro rfl; exact ⟨_, [], rfl, rfl, rfl⟩

end Datalog.HornClauses
