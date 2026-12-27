import Proofs.Basic
/-!
# Lesson 25: what adding a literal can do
-/

namespace Datalog.RuleSearch

/-- The rule derives the example e from the facts D. -/
def Covers (D : DB (Fact C)) (r : VRule C) (e : Fact C) : Prop :=
  ∃ s, r.head.fill s = e ∧ ∀ a ∈ r.body, D (a.fill s)

/-- **A longer body covers less.**  So a rule that is too general is
    mended by adding literals, and one that misses a positive example
    never gets it back: the search can prune there. -/
theorem specialise (D : DB (Fact C)) (head : Atom C) (body more : List (Atom C)) (e : Fact C) :
    Covers D ⟨head, body ++ more⟩ e → Covers D ⟨head, body⟩ e :=
  fun ⟨s, hs, h⟩ => ⟨s, hs, fun a ha => h a (List.mem_append_left _ ha)⟩

end Datalog.RuleSearch
