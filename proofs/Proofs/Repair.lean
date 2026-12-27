import Proofs.Incremental
/-!
# Lesson 30: repairing stored answers by the age of their proofs

The rules are ground, as everywhere in these files, and a change is a
change of rules: a fact stated or retracted is a rule with an empty body
that came or went.  So is a rule under `not q`, once `q` is settled a
stratum below: it is there if `q` is absent, and not there if it holds.
-/

namespace Datalog.Repair

/-- What `_withdraw` leaves behind: every fact kept is still derived by
    some rule from other facts kept, each *older* than itself. -/
def Supported (New : Program F) (age : F → Nat) (Kept : DB F) : Prop :=
  ∀ f, Kept f → ∃ r, New r ∧ r.head = f ∧ ∀ b ∈ r.body, Kept b ∧ age b < age f

/-- Such facts all hold.  An age cannot fall for ever, so following the
    support back ends at facts that need none. -/
theorem kept_hold {New : Program F} {age : F → Nat} {Kept : DB F}
    (h : Supported New age Kept) : ∀ f, Kept f → Holds New f := by
  have upto : ∀ n f, age f < n → Kept f → Holds New f := by
    intro n
    induction n with
    | zero => intro f lt; exact absurd lt (Nat.not_lt_zero _)
    | succ n ih =>
      intro f lt kept
      obtain ⟨r, hr, rfl, below⟩ := h f kept
      exact .rule r hr fun b hb =>
        ih b (Nat.lt_of_lt_of_le (below b hb).2 (Nat.le_of_lt_succ lt)) (below b hb).1
  exact fun f => upto (age f + 1) f (Nat.lt_succ_self _)

/-- **The repair is right.**  Carry on from the facts kept, and the
    result is what evaluating from nothing would give. -/
theorem repair {New : Program F} {age : F → Nat} {Kept : DB F}
    (h : Supported New age Kept) :
    ∀ f, Holds (Incremental.from_ Kept New) f ↔ Holds New f :=
  Incremental.from_known (kept_hold h)

/-- **Why age matters.**  Leave it out and two facts can keep each other,
    each derived from the other and neither of them true. -/
theorem without_age : ∃ (New : Program Bool) (Kept : DB Bool),
    (∀ f, Kept f → ∃ r, New r ∧ r.head = f ∧ ∀ b ∈ r.body, Kept b) ∧
    ∀ f, Kept f ∧ ¬ Holds New f := by
  refine ⟨fun r => ∃ f, r = ⟨f, [!f]⟩, fun _ => True,
    fun f _ => ⟨⟨f, [!f]⟩, ⟨f, rfl⟩, rfl, fun _ _ => trivial⟩,
    fun f => ⟨trivial, fun h => ?_⟩⟩
  have none : ∀ g, Holds (fun r => ∃ f, r = (⟨f, [!f]⟩ : Rule Bool)) g → False := by
    intro g hg
    induction hg with
    | rule r hr _ ih =>
      obtain ⟨f, rfl⟩ := hr
      exact ih (!f) (List.mem_singleton.mpr rfl)
  exact none f h

/-- **Where to start.**  A rule that has something to add to the facts
    kept is a new rule, or has a premise that is new, or gives back a
    fact that was withdrawn.  No other needs to be run. -/
theorem where_to_start {Old New : Program F} {Kept : DB F} {r : Rule F}
    (_ : New r) (adds : ¬ Kept r.head) :
    ¬ Old r ∨ (∃ b ∈ r.body, ¬ Holds Old b) ∨ (Holds Old r.head ∧ ¬ Kept r.head) :=
  Classical.byContradiction fun no =>
    have old : Old r := Classical.byContradiction fun n => no (.inl n)
    have body : ∀ b ∈ r.body, Holds Old b := fun b hb =>
      Classical.byContradiction fun n => no (.inr (.inl ⟨b, hb, n⟩))
    no (.inr (.inr ⟨.rule r old body, adds⟩))

/-- A constraint's body, `pos` and `not neg`, is satisfied. -/
def Broken (db : DB F) (pos neg : List F) : Prop :=
  (∀ a ∈ pos, db a) ∧ ∀ a ∈ neg, ¬ db a

/-- **Who broke it.**  A counterexample that was not there before has a
    fact that came, or a `not` whose fact went.  So the check at commit
    can start from the change. -/
theorem who_broke_it {before after : DB F} {pos neg : List F}
    (now : Broken after pos neg) (fine : ¬ Broken before pos neg) :
    (∃ a ∈ pos, after a ∧ ¬ before a) ∨ (∃ a ∈ neg, before a ∧ ¬ after a) :=
  Classical.byContradiction fun no => fine
    ⟨fun a ha => Classical.byContradiction fun n => no (.inl ⟨a, ha, now.1 a ha, n⟩),
     fun a ha old => no (.inr ⟨a, ha, old, now.2 a ha⟩)⟩

end Datalog.Repair
