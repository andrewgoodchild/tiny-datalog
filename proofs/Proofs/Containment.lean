import Proofs.Basic
/-!
# Lesson 16: containment is a homomorphism
-/

namespace Datalog.Containment

/-- A conjunctive query. -/
structure Query (K : Type) where
  head : List (Term K)
  body : List (Atom K)

/-- The answers of q on the database D, whose values are of type V. -/
def Query.answers (q : Query K) (c : K → V) (D : DB (Fact V)) (t : List V) : Prop :=
  ∃ s : String → V, (∀ a ∈ q.body, D (a.into c s)) ∧ q.head.map (Term.into c s) = t

def Term.subst (h : String → Term K) : Term K → Term K
  | .var x => h x
  | .const k => .const k
def Atom.subst (h : String → Term K) (a : Atom K) : Atom K :=
  ⟨a.pred, a.args.map (Term.subst h)⟩

/-- A map from q₂'s variables to q₁'s terms that sends every literal of
    q₂ to a literal of q₁, and the head to the head. -/
def Homomorphism (q₂ q₁ : Query K) (h : String → Term K) : Prop :=
  (∀ a ∈ q₂.body, Atom.subst h a ∈ q₁.body) ∧ q₂.head.map (Term.subst h) = q₁.head

/-- **Chandra and Merlin, 1977.**  On the left, a search through
    finitely many maps.  On the right, every database there could be. -/
theorem containment (q₁ q₂ : Query K) :
    (∃ h, Homomorphism q₂ q₁ h) ↔
    ∀ (V : Type) (c : K → V), (∀ a b, c a = c b → a = b) →
      ∀ D t, q₁.answers c D t → q₂.answers c D t := by
  constructor
  · -- follow the map, then q₁'s own match
    intro ⟨h, hb, hh⟩ V c _ D t ⟨s, hs, ht⟩
    have both : Term.into c (fun x => (h x).into c s) = fun u => (Term.subst h u).into c s :=
      funext fun u => by cases u <;> rfl
    refine ⟨fun x => (h x).into c s, fun a ha => ?_, ?_⟩
    · have := hs _ (hb a ha)
      simpa [Atom.into, Atom.subst, both, Function.comp_def] using this
    · rw [← ht, ← hh]
      simp [both, Function.comp_def]
  · -- the trick: ask q₂ about one database, q₁'s own body with its
    -- variables frozen into values
    intro all
    have id_into : Term.into .const .var = (id : Term K → Term K) :=
      funext fun u => by cases u <;> rfl
    obtain ⟨h, hb, hh⟩ := all (Term K) .const (fun _ _ e => by cases e; rfl)
      (fun f => ∃ a ∈ q₁.body, f = (a.pred, a.args)) q₁.head
      ⟨.var, fun a ha => ⟨a, ha, by simp [Atom.into, id_into]⟩, by simp [id_into]⟩
    have same : Term.into .const h = Term.subst h := funext fun u => by cases u <;> rfl
    refine ⟨h, fun a ha => ?_, by rw [← hh]; simp [same]⟩
    obtain ⟨b, hb', e⟩ := hb a ha
    have : Atom.subst h a = b := by
      cases b
      simp only [Atom.into, Prod.mk.injEq] at e
      simp [Atom.subst, ← e.1, ← e.2, same]
    exact this ▸ hb'

end Datalog.Containment
