/-!
# Lesson 12: the nine rules decide subsumption

`C` is subsumed by `D` if every possible instance of C is one of D, in
every world that satisfies the ontology.  The ontology is already in the
four normal forms `subsumption.py` compiles to.
-/

namespace Datalog.Subsumption

/-- N names concepts, R names roles. -/
structure Ontology (N R : Type) where
  concept : N → Prop
  bot : N
  isa1 : N → N → Prop            -- D ⊑ E
  isa2 : N → N → N → Prop        -- D₁ ⊓ D₂ ⊑ E
  isaSome : N → R → N → Prop     -- D ⊑ ∃R.E
  someIsa : R → N → N → Prop     -- ∃R.D ⊑ E
  subrole : R → R → Prop         -- R ⊑ S
  chain : R → R → R → Prop       -- R ∘ S ⊑ T
  named : isaSome d r e → concept e

mutual
/-- `subs`, as the compiled Datalog program derives it. -/
inductive Subs (O : Ontology N R) : N → N → Prop
  | refl : O.concept c → Subs O c c
  | isa1 : Subs O c d → O.isa1 d e → Subs O c e
  | isa2 : Subs O c d₁ → Subs O c d₂ → O.isa2 d₁ d₂ e → Subs O c e
  | some : Link O c r d → Subs O d d' → O.someIsa r d' e → Subs O c e
  | bot : Subs O c O.bot → O.concept e → Subs O c e
  | dead : Link O c r d → Subs O d O.bot → Subs O c O.bot
inductive Link (O : Ontology N R) : N → R → N → Prop
  | mk : Subs O c d → O.isaSome d r e → Link O c r e
  | sub : Link O c r e → O.subrole r s → Link O c s e
  | chain : Link O c r d → Link O d s e → O.chain r s t → Link O c t e
end

/-- A world: things, which concepts they fall under, and their roles. -/
structure World (N R Thing : Type) where
  is : N → Thing → Prop
  rel : R → Thing → Thing → Prop

structure World.Satisfies (W : World N R Thing) (O : Ontology N R) : Prop where
  bot : ∀ x, ¬ W.is O.bot x
  isa1 : O.isa1 d e → ∀ x, W.is d x → W.is e x
  isa2 : O.isa2 d₁ d₂ e → ∀ x, W.is d₁ x → W.is d₂ x → W.is e x
  isaSome : O.isaSome d r e → ∀ x, W.is d x → ∃ y, W.rel r x y ∧ W.is e y
  someIsa : O.someIsa r d e → ∀ x y, W.rel r x y → W.is d y → W.is e x
  subrole : O.subrole r s → ∀ x y, W.rel r x y → W.rel s x y
  chain : O.chain r s t → ∀ x y z, W.rel r x y → W.rel s y z → W.rel t x z

/-- What the rules derive is true in every world. -/
theorem sound {O : Ontology N R} {W : World N R Thing} (h : W.Satisfies O) :
    ∀ {c d}, Subs O c d → ∀ x, W.is c x → W.is d x := by
  intro c d s
  refine Subs.rec (motive_1 := fun c d _ => ∀ x, W.is c x → W.is d x)
    (motive_2 := fun c r d _ => ∀ x, W.is c x → ∃ y, W.rel r x y ∧ W.is d y)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ s
  · exact fun _ _ hx => hx
  · exact fun _ a ih x hx => h.isa1 a x (ih x hx)
  · exact fun _ _ a i j x hx => h.isa2 a x (i x hx) (j x hx)
  · intro _ _ _ _ _ _ _ a i j x hx
    obtain ⟨y, hr, hy⟩ := i x hx
    exact h.someIsa a x y hr (j y hy)
  · exact fun _ _ ih x hx => absurd (ih x hx) (h.bot x)
  · intro _ _ _ _ _ i j x hx
    obtain ⟨y, _, hy⟩ := i x hx
    exact absurd (j y hy) (h.bot y)
  · exact fun _ a ih x hx => h.isaSome a x (ih x hx)
  · intro _ _ _ _ _ a i x hx
    obtain ⟨y, hr, hy⟩ := i x hx
    exact ⟨y, h.subrole a x y hr, hy⟩
  · intro _ _ _ _ _ _ _ _ a i j x hx
    obtain ⟨y, hr, hy⟩ := i x hx
    obtain ⟨z, hs, hz⟩ := j y hy
    exact ⟨z, h.chain a x y z hr hs, hz⟩

/-- The trick for the other direction: build one world out of the
    derived facts.  Its things are the concepts themselves (those that
    can have instances), and `C` is a `D` if `subs(C, D)` was derived. -/
def canonical (O : Ontology N R) :
    World N R {c : N // O.concept c ∧ ¬ Subs O c O.bot} where
  is d c := Subs O c.1 d
  rel r c d := Link O c.1 r d.1

theorem canonical_satisfies (O : Ontology N R) : (canonical O).Satisfies O where
  bot x := x.2.2
  isa1 a _ h := .isa1 h a
  isa2 a _ h k := .isa2 h k a
  someIsa a _ _ l h := .some l h a
  subrole a _ _ l := .sub l a
  chain a _ _ _ l k := .chain l k a
  isaSome := by
    intro d r e a x h
    have link : Link O x.1 r e := .mk h a
    exact ⟨⟨e, O.named a, fun dead => x.2.2 (.dead link dead)⟩, link, .refl (O.named a)⟩

/-- **The classifier finds every subsumption, and only those.** -/
theorem classifier (O : Ontology N R) (hc : O.concept c) (hd : O.concept d) :
    Subs O c d ↔ ∀ (Thing : Type) (W : World N R Thing), W.Satisfies O →
      ∀ x, W.is c x → W.is d x := by
  refine ⟨fun s _ _ h => sound h s, fun h => ?_⟩
  by_cases dead : Subs O c O.bot
  · exact .bot dead hd
  · exact h _ (canonical O) (canonical_satisfies O) ⟨c, hc, dead⟩ (.refl hc)

end Datalog.Subsumption
