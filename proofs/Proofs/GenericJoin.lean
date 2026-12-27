/-!
# Lesson 29: joining one variable at a time finds the same solutions
-/

namespace Datalog.GenericJoin

variable {X V : Type} [DecidableEq X] [DecidableEq V]

/-- A body literal: its variables, and its facts.  A fact is given as
    the value it has for each variable. -/
structure Lit (X V : Type) where
  vars : List X
  facts : List (X → V)

/-- s satisfies the literal: some fact agrees on all its variables. -/
def Lit.holds (a : Lit X V) (s : X → V) : Prop := ∃ f ∈ a.facts, ∀ y ∈ a.vars, f y = s y

/-- The values for x in the facts that agree with s on the variables
    already `done`.  In the engine, the keys of one node of a trie. -/
def Lit.values (a : Lit X V) (done : List X) (s : X → V) (x : X) : List V :=
  (a.facts.filter fun f => decide (∀ y ∈ a.vars, y ∈ done → f y = s y)).map (· x)

def set (s : X → V) (x : X) (v : V) : X → V := fun y => if y = x then v else s y

/-- The algorithm.  `pick` chooses which literal's values to go through;
    the rest are looked up.  The engine picks the shortest list. -/
def join (body : List (Lit X V)) (pick : List (List V) → List V) :
    List X → List X → (X → V) → List (X → V)
  | [], _, s => [s]
  | x :: xs, done, s =>
    let here := (body.filter (x ∈ ·.vars)).map (·.values done s x)
    ((pick here).filter fun v => decide (∀ l ∈ here, v ∈ l)).flatMap fun v =>
      join body pick xs (x :: done) (set s x v)

theorem mem_values {a : Lit X V} {done : List X} {s : X → V} {x : X} {v : V} :
    v ∈ a.values done s x ↔
      ∃ f ∈ a.facts, (∀ y ∈ a.vars, y ∈ done → f y = s y) ∧ f x = v := by
  simp [Lit.values, and_assoc]

/-- The invariant: every literal still has a fact that agrees with the
    values chosen so far. -/
theorem join_iff {body : List (Lit X V)} {pick : List (List V) → List V}
    (hp : ∀ l, l ≠ [] → pick l ∈ l) :
    ∀ (xs done : List X) (s : X → V), (done ++ xs).Nodup →
      (∀ a ∈ body, ∀ y ∈ a.vars, y ∈ done ++ xs) →
      (∀ x ∈ xs, ∃ a ∈ body, x ∈ a.vars) →
      (∀ a ∈ body, ∃ f ∈ a.facts, ∀ y ∈ a.vars, y ∈ done → f y = s y) →
      ∀ t, (∃ u ∈ join body pick xs done s, ∀ y ∈ done ++ xs, u y = t y) ↔
        (∀ y ∈ done, s y = t y) ∧ ∀ a ∈ body, a.holds t := by
  intro xs
  induction xs with
  | nil =>
    intro done s _ inside _ inv t
    simp only [join, List.mem_singleton, exists_eq_left, List.append_nil] at *
    refine ⟨fun h => ⟨h, fun a ha => ?_⟩, fun h => h.1⟩
    obtain ⟨f, hf, e⟩ := inv a ha
    exact ⟨f, hf, fun y hy => (e y hy (inside a ha y hy)).trans (h y (inside a ha y hy))⟩
  | cons x xs ih =>
    intro done s nodup inside covered inv t
    have fresh : x ∉ done := fun h =>
      (List.nodup_append.mp nodup).2.2 x h x (.head _) rfl
    have perm : ∀ y, y ∈ done ++ x :: xs ↔ y ∈ (x :: done) ++ xs := by
      intro y; simp [or_left_comm]
    have nodup' : ((x :: done) ++ xs).Nodup :=
      (List.perm_middle.nodup_iff).mp nodup
    have old : ∀ v, ∀ y ∈ done, set s x v y = s y := by
      intro v y hy
      have : y ≠ x := fun e => fresh (e ▸ hy)
      simp [set, this]
    have new : ∀ v, set s x v x = v := by simp [set]
    obtain ⟨a₀, ha₀, hx₀⟩ := covered x (.head _)
    have cand : ∀ v, v ∈ (pick ((body.filter (x ∈ ·.vars)).map (·.values done s x))).filter
          (fun v => decide (∀ l ∈ (body.filter (x ∈ ·.vars)).map (·.values done s x), v ∈ l)) ↔
        ∀ a ∈ body, x ∈ a.vars → v ∈ a.values done s x := by
      intro v
      rw [List.mem_filter, decide_eq_true_iff]
      constructor
      · intro ⟨_, h⟩ a ha hx
        exact h _ (List.mem_map.mpr ⟨a, by simp [ha, hx], rfl⟩)
      · intro h
        have all : ∀ l ∈ (body.filter (x ∈ ·.vars)).map (·.values done s x), v ∈ l := by
          intro l hl
          obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hl
          have := List.mem_filter.mp ha
          exact h a this.1 (by simpa using this.2)
        refine ⟨all _ (hp _ fun e => ?_), all⟩
        have : a₀.values done s x ∈ (body.filter (x ∈ ·.vars)).map (·.values done s x) :=
          List.mem_map.mpr ⟨a₀, by simp [ha₀, hx₀], rfl⟩
        rw [e] at this; cases this
    -- a value every literal here has keeps the invariant
    have inv' : ∀ v, (∀ a ∈ body, x ∈ a.vars → v ∈ a.values done s x) →
        ∀ a ∈ body, ∃ f ∈ a.facts, ∀ y ∈ a.vars, y ∈ x :: done → f y = set s x v y := by
      intro v hv a ha
      by_cases hx : x ∈ a.vars
      · obtain ⟨f, hf, e, ev⟩ := mem_values.mp (hv a ha hx)
        refine ⟨f, hf, fun y hy hd => ?_⟩
        rcases List.mem_cons.mp hd with rfl | hd
        · rw [new, ev]
        · rw [old v y hd, e y hy hd]
      · obtain ⟨f, hf, e⟩ := inv a ha
        refine ⟨f, hf, fun y hy hd => ?_⟩
        rcases List.mem_cons.mp hd with rfl | hd
        · exact absurd hy hx
        · rw [old v y hd, e y hy hd]
    have go := fun v hv => ih (x :: done) (set s x v) nodup'
      (fun a ha y hy => (perm y).mp (inside a ha y hy))
      (fun y hy => covered y (.tail _ hy)) (inv' v hv) t
    simp only [join, List.mem_flatMap]
    constructor
    · rintro ⟨u, ⟨v, hv, hu⟩, e⟩
      obtain ⟨h, sat⟩ := (go v ((cand v).mp hv)).mp ⟨u, hu, fun y hy => e y ((perm y).mpr hy)⟩
      exact ⟨fun y hy => (old v y hy) ▸ h y (.tail _ hy), sat⟩
    · intro ⟨h, sat⟩
      have hv : ∀ a ∈ body, x ∈ a.vars → t x ∈ a.values done s x := by
        intro a ha hx
        obtain ⟨f, hf, e⟩ := sat a ha
        exact mem_values.mpr ⟨f, hf, fun y hy hd => (e y hy).trans (h y hd).symm, e x hx⟩
      obtain ⟨u, hu, e⟩ := (go (t x) hv).mpr ⟨fun y hy => by
        rcases List.mem_cons.mp hy with rfl | hy
        · exact new _
        · rw [old _ y hy, h y hy], sat⟩
      exact ⟨u, ⟨t x, (cand _).mpr hv, hu⟩, fun y hy => e y ((perm y).mp hy)⟩

/-- **The join finds the solutions of the body, all of them and nothing
    else**, whichever literal is picked and in whatever order the
    variables come.  Those choices are only about speed. -/
theorem finds_the_solutions (body : List (Lit X V)) (pick : List (List V) → List V)
    (hp : ∀ l, l ≠ [] → pick l ∈ l) (order : List X) (nodup : order.Nodup)
    (vars : ∀ y, y ∈ order ↔ ∃ a ∈ body, y ∈ a.vars)
    (nonempty : ∀ a ∈ body, a.facts ≠ []) (start t : X → V) :
    (∃ u ∈ join body pick order [] start, ∀ y ∈ order, u y = t y) ↔
      ∀ a ∈ body, a.holds t := by
  have := join_iff hp order [] start (by simpa using nodup)
    (fun a ha y hy => by simpa using (vars y).mpr ⟨a, ha, hy⟩)
    (fun x hx => (vars x).mp hx)
    (fun a ha => by
      obtain ⟨f, hf⟩ := List.exists_mem_of_ne_nil _ (nonempty a ha)
      exact ⟨f, hf, fun _ _ h => nomatch h⟩) t
  simpa using this

end Datalog.GenericJoin
