/-!
# What the other files share

A Datalog program with variables stands for its **ground instances**:
every rule with every way of filling in its variables.  Most theorems
about Datalog need nothing more than that, so most files here are about
ground rules, over any type `F` of facts.  `ground` is the bridge.

No library is used, only what comes with Lean.
-/

namespace Datalog

/-- A set of facts. -/
abbrev DB (F : Type) := F → Prop

/-- A ground rule: `head :- body.`  A fact is a rule with no body. -/
structure Rule (F : Type) where
  head : F
  body : List F

abbrev Program (F : Type) := Rule F → Prop

/-- What a program derives.  A proof of `Holds P f` in Lean *is* a
    derivation tree: a rule, and a proof for each fact of its body. -/
inductive Holds (P : Program F) : DB F
  | rule (r : Rule F) : P r → (∀ b ∈ r.body, Holds P b) → Holds P r.head

/-- `M` is a model of `P` if no rule can add to it. -/
def Model (P : Program F) (M : DB F) : Prop :=
  ∀ r, P r → (∀ b ∈ r.body, M b) → M r.head

/-- What a program derives is a model of it... -/
theorem holds_model (P : Program F) : Model P (Holds P) :=
  fun r hr hb => .rule r hr hb

/-- ...and is inside every other. -/
theorem holds_least {P : Program F} {M : DB F} (hM : Model P M) :
    ∀ f, Holds P f → M f := by
  intro f h
  induction h with
  | rule r hr _ ih => exact hM r hr ih

/-- More rules, or more facts, never lose an answer. -/
theorem Holds.mono {P Q : Program F} (h : ∀ r, P r → Q r) :
    ∀ f, Holds P f → Holds Q f :=
  holds_least fun r hr hb => .rule r (h r hr) hb

/-! ## Rules with variables -/

inductive Term (C : Type) where
  | var (x : String)
  | const (c : C)

structure Atom (C : Type) where
  pred : String
  args : List (Term C)

/-- A rule as `core.py` parses it (positive literals only). -/
structure VRule (C : Type) where
  head : Atom C
  body : List (Atom C)

/-- A ground fact: a predicate and its values. -/
abbrev Fact (C : Type) := String × List C

def Term.fill (s : String → C) : Term C → C
  | .var x => s x
  | .const c => c

def Atom.fill (s : String → C) (a : Atom C) : Fact C :=
  (a.pred, a.args.map (Term.fill s))

/-- The ground instances of a list of rules. -/
def ground (P : List (VRule C)) : Program (Fact C) :=
  fun g => ∃ r ∈ P, ∃ s : String → C,
    g = ⟨r.head.fill s, r.body.map (Atom.fill s)⟩

/-- The same over another kind of value: `c` says what each constant is. -/
def Term.into (c : C → V) (s : String → V) : Term C → V
  | .var x => s x
  | .const k => c k

def Atom.into (c : C → V) (s : String → V) (a : Atom C) : Fact V :=
  (a.pred, a.args.map (Term.into c s))

end Datalog
