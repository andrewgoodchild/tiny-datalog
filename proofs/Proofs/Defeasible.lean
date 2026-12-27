/-!
# Lesson 18: defeasible logic does not contradict itself
-/

namespace Datalog.Defeasible

/-- A theory.  L is the type of literals, R names the rules. -/
structure Theory (L R : Type) where
  neg : L → L
  neg_neg : ∀ q, neg (neg q) = q
  fact : L → Prop
  head : R → L
  body : R → List L
  strict : R → Prop
  supports : R → Prop            -- strict or defeasible: not a defeater
  sup : R → R → Prop             -- `r₁ > r₂`

variable {L R : Type} (T : Theory L R)

/-- (+Δ, −Δ) provable in at most n steps. -/
def strictTags : Nat → (L → Prop) × (L → Prop)
  | 0 => (fun _ => False, fun _ => False)
  | n+1 =>
    let (plus, minus) := strictTags n
    (fun q => T.fact q ∨ ∃ r, T.strict r ∧ T.head r = q ∧ ∀ b ∈ T.body r, plus b,
     fun q => ¬ T.fact q ∧ ∀ r, T.strict r → T.head r = q → ∃ b ∈ T.body r, minus b)

def Theory.definitely (q : L) : Prop := ∃ n, (strictTags T n).1 q
def Theory.notDefinitely (q : L) : Prop := ∃ n, (strictTags T n).2 q

/-- Nothing is both +Δ and −Δ. -/
theorem strict_coherent (q : L) : ¬ (T.definitely q ∧ T.notDefinitely q) := by
  have key : ∀ n m q, ¬ ((strictTags T n).1 q ∧ (strictTags T m).2 q) := by
    intro n
    induction n with
    | zero => exact fun _ _ h => h.1
    | succ n ih =>
      intro m q ⟨p, d⟩
      cases m with
      | zero => exact d
      | succ m =>
        rcases p with p | ⟨r, hr, e, a⟩
        · exact d.1 p
        · obtain ⟨b, hb, x⟩ := d.2 r hr e
          exact ih m b ⟨a b hb, x⟩
  exact fun ⟨⟨n, p⟩, ⟨m, d⟩⟩ => key n m q ⟨p, d⟩

/-- (+∂, −∂) provable in at most n steps, as lesson 18 defines them. -/
def tags : Nat → (L → Prop) × (L → Prop)
  | 0 => (fun _ => False, fun _ => False)
  | n+1 =>
    let (plus, minus) := tags n
    let applies := fun r => ∀ b ∈ T.body r, plus b
    let dead := fun r => ∃ b ∈ T.body r, minus b
    (fun q => T.definitely q ∨
      (∃ r, T.supports r ∧ T.head r = q ∧ applies r) ∧ T.notDefinitely (T.neg q) ∧
      ∀ s, T.head s = T.neg q → dead s ∨
        ∃ t, T.supports t ∧ T.head t = q ∧ applies t ∧ T.sup t s,
     fun q => T.notDefinitely q ∧
      ((∀ r, T.supports r → T.head r = q → dead r) ∨ T.definitely (T.neg q) ∨
       ∃ s, T.head s = T.neg q ∧ applies s ∧
        ∀ t, T.supports t → T.head t = q → dead t ∨ ¬ T.sup t s))

/-- Nothing is both proved and proved unprovable. -/
theorem coherent : ∀ k n m, n + m ≤ k → ∀ q, ¬ ((tags T n).1 q ∧ (tags T m).2 q) := by
  intro k
  induction k with
  | zero =>
    intro n m h q ⟨p, _⟩
    have : n = 0 := by omega
    subst this; exact p
  | succ k ih =>
    intro n m h q ⟨p, d⟩
    cases n with
    | zero => exact p
    | succ n =>
      cases m with
      | zero => exact d
      | succ m =>
        obtain ⟨nd, d⟩ := d
        -- a rule cannot both apply and be dead, by the steps before
        have clash : ∀ r, (∀ b ∈ T.body r, (tags T n).1 b) →
            (∃ b ∈ T.body r, (tags T m).2 b) → False :=
          fun r a ⟨b, hb, x⟩ => ih n m (by omega) b ⟨a b hb, x⟩
        have clash' : ∀ r, (∀ b ∈ T.body r, (tags T m).1 b) →
            (∃ b ∈ T.body r, (tags T n).2 b) → False :=
          fun r a ⟨b, hb, x⟩ => ih m n (by omega) b ⟨a b hb, x⟩
        rcases p with p | ⟨⟨r, hr, e, ar⟩, nn, att⟩
        · exact strict_coherent T q ⟨p, nd⟩
        · rcases d with d | d | ⟨s, hs, as, d⟩
          · exact clash r ar (d r hr e)
          · exact strict_coherent T _ ⟨d, nn⟩
          · rcases att s hs with x | ⟨t, ht, et, at', gt⟩
            · exact clash' s as x
            · rcases d t ht et with y | y
              · exact clash t at' y
              · exact y gt

/-- **If `q` and `~q` both come out defeasibly, both were already
    definite**: the contradiction is in the strict part, not made by the
    defaults.  This needs `>` to have no endless upward chain, which for
    finitely many rules means no cycle. -/
theorem consistent (wf : WellFounded T.sup) {n m : Nat} {q : L}
    (p : (tags T n).1 q) (p' : (tags T m).1 (T.neg q)) :
    T.definitely q ∧ T.definitely (T.neg q) := by
  cases n with
  | zero => exact p.elim
  | succ n =>
    cases m with
    | zero => exact p'.elim
    | succ m =>
      rcases p with p | ⟨⟨r, _, er, ar⟩, nn, att⟩
      · rcases p' with p' | ⟨_, nn', _⟩
        · exact ⟨p, p'⟩
        · rw [T.neg_neg] at nn'; exact absurd ⟨p, nn'⟩ (strict_coherent T q)
      · rcases p' with p' | ⟨_, _, att'⟩
        · exact absurd ⟨p', nn⟩ (strict_coherent T _)
        · -- the trick: an applicable rule on either side must be beaten by
          -- an applicable rule on the other, and that one by another, for
          -- ever upward
          have climb : ∀ s, ((T.head s = T.neg q ∧ ∀ b ∈ T.body s, (tags T m).1 b) ∨
              (T.head s = q ∧ ∀ b ∈ T.body s, (tags T n).1 b)) → False := by
            intro s
            induction s using wf.induction with
            | _ s ih =>
              rintro (⟨e, a⟩ | ⟨e, a⟩)
              · rcases att s e with ⟨b, hb, x⟩ | ⟨t, _, et, at', gt⟩
                · exact coherent T _ m n (Nat.le_refl _) b ⟨a b hb, x⟩
                · exact ih t gt (.inr ⟨et, at'⟩)
              · rcases att' s (by rw [T.neg_neg]; exact e) with ⟨b, hb, x⟩ | ⟨t, _, et, at', gt⟩
                · exact coherent T _ n m (Nat.le_refl _) b ⟨a b hb, x⟩
                · exact ih t gt (.inl ⟨et, at'⟩)
          exact (climb r (.inr ⟨er, ar⟩)).elim

end Datalog.Defeasible
