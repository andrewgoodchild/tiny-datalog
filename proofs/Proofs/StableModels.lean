import Proofs.Negation
/-!
# Lesson 5: beyond stratification
-/

namespace Datalog.StableModels

/-- `p :- not q.` -/
def ifNot (p q : F) : NRule F := ⟨p, [], [q]⟩

theorem inv {P : NProgram F} (d : Holds (reduct P M) f) :
    ∃ r, P r ∧ r.head = f ∧ ∀ a ∈ r.neg, ¬ M a := by
  cases d with
  | rule g hg _ => obtain ⟨r, hr, rfl, hn⟩ := hg; exact ⟨r, hr, rfl, hn⟩

theorem ifNot_holds {P : NProgram F} (h : P (ifNot p q)) (hq : ¬ M q) :
    Holds (reduct P M) p :=
  .rule ⟨p, []⟩ ⟨_, h, rfl, fun a ha => by cases List.mem_singleton.mp ha; exact hq⟩
    (fun _ h => nomatch h)

/-- The barber: `p :- not p.` has no stable model. -/
theorem no_model (p : F) : ¬ ∃ M, Stable (· = ifNot p p) M := by
  intro ⟨M, h⟩
  have no : ¬ M p := fun m => by
    obtain ⟨r, rfl, _, hn⟩ := inv ((h p).mp m)
    exact hn p (.head _) m
  exact no ((h p).mpr (ifNot_holds rfl no))

/-- `p :- not q.  q :- not p.` -/
def Pair (p q : F) : NProgram F := fun r => r = ifNot p q ∨ r = ifNot q p

theorem pair_stable {p q : F} (hne : p ≠ q) : Stable (Pair p q) (· = p) := by
  intro f
  constructor
  · rintro rfl; exact ifNot_holds (.inl rfl) (fun h => hne h.symm)
  · intro d
    obtain ⟨r, hr, hf, hn⟩ := inv d
    cases hr with
    | inl e => subst e; exact hf.symm
    | inr e => subst e; exact absurd rfl (hn p (.head _))

/-- It has two. -/
theorem two_models {p q : F} (hne : p ≠ q) :
    ∃ M N, Stable (Pair p q) M ∧ Stable (Pair p q) N ∧ M p ∧ ¬ N p := by
  have flip : Pair p q = Pair q p := by
    funext r; exact propext ⟨Or.symm, Or.symm⟩
  exact ⟨_, _, pair_stable hne, flip ▸ pair_stable hne.symm, rfl, hne⟩

/-! ## The well-founded model -/

/-- What follows if `M` is used to answer the negations. -/
def gamma (P : NProgram F) (M : DB F) : DB F := Holds (reduct P M)

/-- Believing more makes fewer negations succeed, and derives less. -/
theorem gamma_anti {P : NProgram F} {M N : DB F} (h : ∀ f, M f → N f) :
    ∀ f, gamma P N f → gamma P M f :=
  Holds.mono fun _ ⟨r, hr, e, hn⟩ => ⟨r, hr, e, fun a ha m => hn a ha (h a m)⟩

/-- The alternating fixpoint: what is certainly true, better each time. -/
def sure (P : NProgram F) : Nat → DB F
  | 0 => fun _ => False
  | n+1 => gamma P (gamma P (sure P n))

/-- Every stable model has everything that is certain, and nothing that
    is not possible. -/
theorem inside_every_stable {P : NProgram F} (hM : Stable P M) (n : Nat) :
    (∀ f, sure P n f → M f) ∧ (∀ f, M f → gamma P (sure P n) f) := by
  have over : ∀ {S : DB F}, (∀ f, S f → M f) → ∀ f, M f → gamma P S f :=
    fun h f m => gamma_anti h f ((hM f).mp m)
  induction n with
  | zero => exact ⟨fun _ h => h.elim, over fun _ h => h.elim⟩
  | succ n ih =>
    have up : ∀ f, sure P (n+1) f → M f := fun f h => (hM f).mpr (gamma_anti ih.2 f h)
    exact ⟨up, over up⟩

end Datalog.StableModels
