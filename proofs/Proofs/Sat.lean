/-!
# Lesson 26: the SAT solver's two moves, and the search they make
-/

namespace Datalog.Sat

/-- (variable, wanted value) -/
abbrev Lit := Nat × Bool
abbrev Clause := List Lit

def Sat (a : Nat → Bool) (cs : List Clause) : Prop := ∀ c ∈ cs, ∃ l ∈ c, a l.1 = l.2
def Satisfiable (cs : List Clause) : Prop := ∃ a, Sat a cs

/-- Set x to b: drop the clauses that satisfies, and the literals it
    makes false. -/
def assign (x : Nat) (b : Bool) (cs : List Clause) : List Clause :=
  (cs.filter fun c => !c.contains (x, b)).map fun c => c.filter fun l => l.1 != x

theorem assign_iff (a : Nat → Bool) (h : a x = b) (cs : List Clause) :
    Sat a (assign x b cs) ↔ Sat a cs := by
  constructor
  · intro s c hc
    by_cases m : (x, b) ∈ c
    · exact ⟨_, m, h⟩
    · obtain ⟨l, hl, e⟩ := s (c.filter fun l => l.1 != x)
        (List.mem_map.mpr ⟨c, by simp [hc, m], rfl⟩)
      exact ⟨l, (List.mem_filter.mp hl).1, e⟩
  · intro s c' hc'
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
    obtain ⟨hc, m⟩ := List.mem_filter.mp hc
    obtain ⟨l, hl, e⟩ := s c hc
    refine ⟨l, List.mem_filter.mpr ⟨hl, ?_⟩, e⟩
    simp only [bne_iff_ne]
    intro ex
    have : l = (x, b) := by cases l; simp_all
    simp [← this, hl] at m

/-- After the assignment x is not mentioned, so its value is free. -/
theorem assign_free (cs : List Clause) :
    Satisfiable (assign x b cs) ↔ ∃ a, a x = b ∧ Sat a cs := by
  constructor
  · intro ⟨a, s⟩
    let a' := fun y => if y = x then b else a y
    have e : a' x = b := by simp [a']
    refine ⟨a', e, (assign_iff a' e cs).mp fun c hc => ?_⟩
    obtain ⟨l, hl, h⟩ := s c hc
    refine ⟨l, hl, ?_⟩
    obtain ⟨d, _, rfl⟩ := List.mem_map.mp hc
    have ne : l.1 ≠ x := by simpa using (List.mem_filter.mp hl).2
    simpa [a', ne] using h
  · exact fun ⟨a, e, s⟩ => ⟨a, (assign_iff a e cs).mpr s⟩

/-- **Split**: try both values. -/
theorem split (x : Nat) (cs : List Clause) :
    Satisfiable cs ↔ Satisfiable (assign x true cs) ∨ Satisfiable (assign x false cs) := by
  rw [assign_free, assign_free]
  constructor
  · intro ⟨a, s⟩
    cases e : a x with
    | true => exact .inl ⟨a, e, s⟩
    | false => exact .inr ⟨a, e, s⟩
  · rintro (⟨a, _, s⟩ | ⟨a, _, s⟩) <;> exact ⟨a, s⟩

/-- **Unit**: a clause with one literal leaves no choice. -/
theorem unit (h : [(x, b)] ∈ cs) : Satisfiable cs ↔ Satisfiable (assign x b cs) := by
  rw [assign_free]
  constructor
  · intro ⟨a, s⟩
    obtain ⟨l, hl, e⟩ := s _ h
    cases List.mem_singleton.mp hl
    exact ⟨a, e, s⟩
  · exact fun ⟨a, _, s⟩ => ⟨a, s⟩

/-- Splitting on each variable in turn. -/
def solve : List Nat → List Clause → Bool
  | [], cs => cs.isEmpty
  | x :: xs, cs => solve xs (assign x true cs) || solve xs (assign x false cs)

/-- **The search answers yes exactly when there is a solution.** -/
theorem solve_iff (xs : List Nat) (cs : List Clause)
    (all : ∀ c ∈ cs, ∀ l ∈ c, l.1 ∈ xs) : solve xs cs = true ↔ Satisfiable cs := by
  induction xs generalizing cs with
  | nil =>
    simp only [solve, List.isEmpty_iff]
    constructor
    · rintro rfl; exact ⟨fun _ => true, fun _ h => nomatch h⟩
    · intro ⟨a, s⟩
      cases cs with
      | nil => rfl
      | cons c cs =>
        obtain ⟨l, hl, _⟩ := s c (.head _)
        exact nomatch all c (.head _) l hl
  | cons x xs ih =>
    have less : ∀ b, ∀ c ∈ assign x b cs, ∀ l ∈ c, l.1 ∈ xs := by
      intro b c hc l hl
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
      obtain ⟨hl, ne⟩ := List.mem_filter.mp hl
      have := all d (List.mem_filter.mp hd).1 l hl
      rcases List.mem_cons.mp this with e | h
      · simp [e] at ne
      · exact h
    rw [split x cs, solve, Bool.or_eq_true, ih _ (less true), ih _ (less false)]

end Datalog.Sat
