import Proofs.Basic
/-!
# Lesson 22: what the chase invents fits every model
-/

namespace Datalog.Chase

/-- `head :- body.`, where the head may have variables the body has not. -/
structure ERule (C : Type) where
  body : List (Atom C)
  head : List (Atom C)

def Occurs (x : String) (l : List (Atom C)) : Prop := ∃ a ∈ l, Term.var x ∈ a.args

/-- A value is a constant or a labelled null, `_:n`. -/
abbrev Val (C : Type) := C ⊕ Nat

/-- M, over any values W, obeys the rule: wherever the body matches,
    *some* choice for the other variables makes the head true. -/
def Obeys (c : C → W) (M : DB (Fact W)) (r : ERule C) : Prop :=
  ∀ s : String → W, (∀ a ∈ r.body, M (a.into c s)) →
    ∃ s' : String → W, (∀ x, Occurs x r.body → s' x = s x) ∧
      ∀ a ∈ r.head, M (a.into c s')

def Fresh (I : DB (Fact (Val C))) (n : Nat) : Prop := ∀ f, I f → Sum.inr n ∉ f.2

/-- One step: match a body, and add the head with new nulls. -/
inductive Step (R : ERule C → Prop) (I : DB (Fact (Val C))) : DB (Fact (Val C)) → Prop
  | fire (r : ERule C) (s e : String → Val C) : R r →
      (∀ a ∈ r.body, I (a.into .inl s)) →
      (∀ x, Occurs x r.body → e x = s x) →
      (∀ x, Occurs x r.head → ¬ Occurs x r.body → ∃ n, e x = .inr n ∧ Fresh I n) →
      (∀ x y, Occurs x r.head → ¬ Occurs x r.body → Occurs y r.head →
        ¬ Occurs y r.body → e x = e y → x = y) →
      Step R I fun f => I f ∨ ∃ a ∈ r.head, f = a.into .inl e

inductive Chase (R : ERule C → Prop) (D : DB (Fact C)) : DB (Fact (Val C)) → Prop
  | start : Chase R D fun f => ∃ g, D g ∧ f = (g.1, g.2.map .inl)
  | step : Chase R D I → Step R I I' → Chase R D I'

/-- h maps I into M, and constants to themselves. -/
def Maps (c : C → W) (h : Val C → W) (I : DB (Fact (Val C))) (M : DB (Fact W)) : Prop :=
  (∀ k, h (.inl k) = c k) ∧ ∀ f, I f → M (f.1, f.2.map h)

theorem into_map {c : C → W} {h : Val C → W} (hc : ∀ k, h (.inl k) = c k)
    (s : String → Val C) (a : Atom C) (s' : String → W)
    (e : ∀ x, Term.var x ∈ a.args → h (s x) = s' x) :
    ((a.into .inl s).1, (a.into .inl s).2.map h) = a.into c s' := by
  simp only [Atom.into, List.map_map, Prod.mk.injEq, true_and]
  refine List.map_congr_left fun t ht => ?_
  cases t with
  | var x => exact e x ht
  | const k => exact hc k

open Classical in
/-- A step keeps the map: send each new null to the value the model
    itself chose there.  This is where "fresh" is needed, twice: the new
    nulls are not values the map already had a place for, and two of
    them never collide. -/
theorem step_maps {R : ERule C → Prop} {c : C → W} {M : DB (Fact W)}
    (obeys : ∀ r, R r → Obeys c M r) {I I' : DB (Fact (Val C))} (st : Step R I I')
    {h : Val C → W} (hm : Maps c h I M) : ∃ h', Maps c h' I' M := by
  cases st with
  | fire r s e hr hb old new inj =>
    obtain ⟨hc, hI⟩ := hm
    have matched : ∀ a ∈ r.body, M (a.into c fun x => h (s x)) := fun a ha =>
      into_map hc s a _ (fun _ _ => rfl) ▸ hI _ (hb a ha)
    obtain ⟨m, hold, hhead⟩ := obeys r hr _ matched
    let New x := Occurs x r.head ∧ ¬ Occurs x r.body
    let h' : Val C → W := fun v => if w : ∃ x, New x ∧ e x = v then m w.choose else h v
    -- a value I already had is sent where it was
    have keep : ∀ f, I f → ∀ v ∈ f.2, h' v = h v := by
      intro f hf v hv
      refine dite_eq_right ?_
      rintro ⟨x, ⟨hx, nx⟩, rfl⟩
      obtain ⟨n, en, fr⟩ := new x hx nx
      exact fr f hf (en ▸ hv)
    have hc' : ∀ k, h' (.inl k) = c k := by
      intro k
      refine (dite_eq_right ?_).trans (hc k)
      rintro ⟨x, ⟨hx, nx⟩, ex⟩
      obtain ⟨n, en, _⟩ := new x hx nx
      rw [en] at ex; cases ex
    refine ⟨h', hc', ?_⟩
    rintro f (hf | ⟨a, ha, rfl⟩)
    · have : f.2.map h' = f.2.map h := List.map_congr_left (keep f hf)
      rw [this]; exact hI f hf
    · refine into_map hc' e a m (fun x hx => ?_) ▸ hhead a ha
      by_cases bx : Occurs x r.body
      · obtain ⟨b, hb', hxb⟩ := bx
        rw [old x ⟨b, hb', hxb⟩, hold x ⟨b, hb', hxb⟩]
        exact keep _ (hb b hb') _ (List.mem_map.mpr ⟨.var x, hxb, rfl⟩)
      · have w : ∃ y, New y ∧ e y = e x := ⟨x, ⟨⟨a, ha, hx⟩, bx⟩, rfl⟩
        have : h' (e x) = m w.choose := dite_eq_left w
        rw [this, inj _ _ w.choose_spec.1.1 w.choose_spec.1.2 ⟨a, ha, hx⟩ bx w.choose_spec.2]

/-- **The chase is universal**: at every point, all it has derived can be
    mapped into every model of the rules that has the data. -/
theorem universal {R : ERule C → Prop} {D : DB (Fact C)} {I : DB (Fact (Val C))}
    [Nonempty W] (ch : Chase R D I) (c : C → W) (M : DB (Fact W)) (obeys : ∀ r, R r → Obeys c M r)
    (data : ∀ g, D g → M (g.1, g.2.map c)) : ∃ h, Maps c h I M := by
  induction ch with
  | start =>
    -- a null is sent anywhere: there are none yet
    have ⟨w⟩ := ‹Nonempty W›
    refine ⟨Sum.elim c fun _ => w, fun _ => rfl, ?_⟩
    rintro _ ⟨g, hg, rfl⟩
    simpa [Function.comp_def] using data g hg
  | step _ st ih => obtain ⟨h, hm⟩ := ih; exact step_maps obeys st hm

/-- So an answer without nulls is **certain**: it is true in all of them. -/
theorem certain {R : ERule C → Prop} {D : DB (Fact C)} {I : DB (Fact (Val C))}
    [Nonempty W] (ch : Chase R D I) (c : C → W) (M : DB (Fact W)) (obeys : ∀ r, R r → Obeys c M r)
    (data : ∀ g, D g → M (g.1, g.2.map c)) (p : String) (ks : List C)
    (h : I (p, ks.map .inl)) : M (p, ks.map c) := by
  obtain ⟨m, hc, hI⟩ := universal ch c M obeys data
  have := hI _ h
  simpa [Function.comp_def, hc] using this

end Datalog.Chase
