import Proofs.Basic
/-!
# Lesson 7: magic sets give the same answers

A **call** is a predicate with its bound arguments filled in, such as
`path(a, ?)`.  It `covers` the facts that would answer it.  `next` is
the call a rule makes for a body literal, once the literals before it
have been matched.
-/

namespace Datalog.MagicSets

structure Calls (F G : Type) where
  covers : G → F → Prop
  next : Rule F → G → List F → F → G
  next_covers : ∀ r g pre b, covers (next r g pre b) b

/-- The rewritten program.  `inl f` is a fact, `inr g` is `magic(g)`. -/
def magic (P : Program F) (C : Calls F G) (query : G) : Program (F ⊕ G) := fun m =>
  -- the query is asked
  m = ⟨.inr query, []⟩ ∨
  -- a call to a rule's head, with the literals before b matched, calls b
  (∃ r g pre b post, P r ∧ C.covers g r.head ∧ r.body = pre ++ b :: post ∧
    m = ⟨.inr (C.next r g pre b), .inr g :: pre.map .inl⟩) ∨
  -- the rule itself, guarded: it runs only if its head was asked for
  (∃ r g, P r ∧ C.covers g r.head ∧ m = ⟨.inl r.head, .inr g :: r.body.map .inl⟩)

/-- Nothing wrong is derived: a guard can only stop a rule. -/
theorem sound {P : Program F} {C : Calls F G} (f : F)
    (h : Holds (magic P C q) (.inl f)) : Holds P f := by
  have model : Model (magic P C q) (Sum.elim (Holds P) fun _ => True) := by
    intro m hm hb
    rcases hm with rfl | ⟨r, g, pre, b, post, _, _, _, rfl⟩ | ⟨r, g, hr, _, rfl⟩
    · trivial
    · trivial
    · exact .rule r hr fun b h => hb (.inl b) (.tail _ (List.mem_map.mpr ⟨b, h, rfl⟩))
  exact holds_least model _ h

/-- Nothing is missed.  The trick is to prove it for *every* call that
    was made, not only the query: the calls a rule makes are other calls. -/
theorem complete {P : Program F} {C : Calls F G} (f : F) (h : Holds P f) :
    ∀ g, Holds (magic P C q) (.inr g) → C.covers g f →
      Holds (magic P C q) (.inl f) := by
  induction h with
  | rule r hr _ ih =>
    intro g hg cov
    -- walk along the body: each literal is called, so found
    have walk : ∀ post pre, r.body = pre ++ post →
        (∀ b ∈ pre, Holds (magic P C q) (.inl b)) →
        ∀ b ∈ r.body, Holds (magic P C q) (.inl b) := by
      intro post
      induction post with
      | nil => intro pre e h; simpa [e] using h
      | cons b post step =>
        intro pre e h
        have called : Holds (magic P C q) (.inr (C.next r g pre b)) := by
          refine .rule ⟨Sum.inr (C.next r g pre b), Sum.inr g :: pre.map Sum.inl⟩
            (.inr (.inl ⟨r, g, pre, b, post, hr, cov, e, rfl⟩)) ?_
          intro x hx
          cases hx with
          | head => exact hg
          | tail _ hx => obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx; exact h y hy
        have found := ih b (by simp [e]) _ called (C.next_covers ..)
        refine step (pre ++ [b]) (by simp [e]) fun x hx => ?_
        rcases List.mem_append.mp hx with hx | hx
        · exact h x hx
        · cases List.mem_singleton.mp hx; exact found
    have body := walk r.body [] rfl (fun _ h => nomatch h)
    refine .rule ⟨Sum.inl r.head, Sum.inr g :: r.body.map Sum.inl⟩
      (.inr (.inr ⟨r, g, hr, cov, rfl⟩)) fun x hx => ?_
    cases hx with
    | head => exact hg
    | tail _ hx => obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx; exact body y hy

/-- **The rewritten program gives the query the same answers.** -/
theorem same_answers (P : Program F) (C : Calls F G) (query : G) (f : F)
    (asked : C.covers query f) :
    Holds (magic P C query) (.inl f) ↔ Holds P f :=
  ⟨sound f, fun h => complete f h query
    (.rule ⟨Sum.inr query, []⟩ (.inl rfl) fun _ h => nomatch h) asked⟩

end Datalog.MagicSets
