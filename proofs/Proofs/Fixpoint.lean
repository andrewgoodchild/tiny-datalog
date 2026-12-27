import Proofs.SafeRules
/-!
# Lesson 2: evaluation by rounds is right, and stops
-/

namespace Datalog.Fixpoint

/-- Naive evaluation: what is known after `n` rounds. -/
def naive (P : Program F) : Nat → DB F
  | 0 => fun _ => False
  | n+1 => fun f => naive P n f ∨ ∃ r, P r ∧ r.head = f ∧ ∀ b ∈ r.body, naive P n b

theorem naive_le {P : Program F} (h : m ≤ n) : ∀ f, naive P m f → naive P n f := by
  induction h with
  | refl => exact fun _ h => h
  | step _ ih => exact fun f h => .inl (ih f h)

/-- A round for each fact of a body: some round has them all. -/
theorem common_round {P : Program F} : ∀ {l : List F},
    (∀ b ∈ l, ∃ n, naive P n b) → ∃ n, ∀ b ∈ l, naive P n b
  | [], _ => ⟨0, fun _ h => nomatch h⟩
  | a :: l, h => by
    obtain ⟨m, hm⟩ := h a (.head _)
    obtain ⟨n, hn⟩ := common_round fun b hb => h b (.tail _ hb)
    refine ⟨max m n, fun b hb => ?_⟩
    cases hb with
    | head => exact naive_le (Nat.le_max_left ..) _ hm
    | tail _ hb => exact naive_le (Nat.le_max_right ..) _ (hn b hb)

/-- The rounds find what has a derivation, and nothing else.  With
    `holds_least`, that is the least model. -/
theorem rounds_find_everything (P : Program F) (f : F) :
    (∃ n, naive P n f) ↔ Holds P f := by
  constructor
  · intro ⟨n, h⟩
    induction n generalizing f with
    | zero => exact h.elim
    | succ n ih =>
      cases h with
      | inl h => exact ih f h
      | inr h =>
        obtain ⟨r, hr, rfl, hb⟩ := h
        exact .rule r hr fun b h => ih b (hb b h)
  · intro h
    induction h with
    | rule r hr _ ih =>
      obtain ⟨n, hn⟩ := common_round ih
      exact ⟨n+1, .inr ⟨r, hr, rfl, hn⟩⟩

/-! ## It stops -/

/-- Once a round adds nothing, no later round does. -/
theorem quiet_stays_quiet {P : Program F}
    (h : ∀ f, naive P (n+1) f → naive P n f) :
    ∀ m f, naive P m f → naive P n f := by
  intro m
  induction m with
  | zero => exact fun _ h => h.elim
  | succ m ih =>
    intro f hf
    cases hf with
    | inl hf => exact ih f hf
    | inr hf =>
      obtain ⟨r, hr, e, hb⟩ := hf
      exact h f (.inr ⟨r, hr, e, fun b hb' => ih b (hb b hb')⟩)

open Classical in
/-- How many of the facts in `U` are known. -/
noncomputable def known (U : List F) (M : DB F) : Nat := (U.filter fun f => decide (M f)).length

theorem known_lt {M N : DB F} (le : ∀ f, M f → N f) :
    ∀ {U : List F}, f ∈ U → N f → ¬ M f → known U M < known U N := by
  have mono : ∀ U : List F, known U M ≤ known U N := by
    intro U
    induction U with
    | nil => exact Nat.le_refl _
    | cons a U ih =>
      simp only [known, List.filter_cons] at ih ⊢
      by_cases h : M a
      · simp only [h, le a h, decide_true, ite_true, List.length_cons]; omega
      · by_cases h' : N a <;> simp [h, h'] <;> omega
  intro U hf hN hM
  induction U with
  | nil => cases hf
  | cons a U ih =>
    have := mono U
    simp only [known, List.filter_cons] at ih this ⊢
    cases hf with
    | head => simp only [hN, hM, decide_true, decide_false, ite_true, List.length_cons]
              simp; omega
    | tail _ hf =>
      have := ih hf
      by_cases h : M a
      · simp only [h, le a h, decide_true, ite_true, List.length_cons]; omega
      · by_cases h' : N a <;> simp [h, h'] <;> omega

/-- If only the facts of a finite list can ever be derived, evaluation
    is finished after at most as many rounds as the list is long. -/
theorem stops {P : Program F} (U : List F) (hU : ∀ f, Holds P f → f ∈ U) :
    ∃ n, n ≤ U.length ∧ ∀ f, Holds P f ↔ naive P n f := by
  -- either some round up to n was quiet, or n facts are known
  have key : ∀ n, (∃ m, m ≤ n ∧ ∀ f, naive P (m+1) f → naive P m f) ∨
      n + 1 ≤ known U (naive P (n+1)) := by
    intro n
    have grow : ∀ m, (∀ f, naive P (m+1) f → naive P m f) ∨
        known U (naive P m) < known U (naive P (m+1)) := by
      intro m
      apply Classical.byCases (fun q => .inl q)
      intro q
      have ⟨f, hf⟩ := Classical.not_forall.mp q
      have ⟨h1, h0⟩ := Classical.not_imp.mp hf
      exact .inr (known_lt (fun _ h => .inl h)
        (hU f ((rounds_find_everything P f).mp ⟨_, h1⟩)) h1 h0)
    induction n with
    | zero =>
      cases grow 0 with
      | inl q => exact .inl ⟨0, Nat.le_refl _, q⟩
      | inr h => exact .inr (by omega)
    | succ n ih =>
      cases ih with
      | inl q => exact .inl (q.elim fun m h => ⟨m, by omega, h.2⟩)
      | inr h =>
        cases grow (n+1) with
        | inl q => exact .inl ⟨n+1, Nat.le_refl _, q⟩
        | inr h' => exact .inr (by omega)
  have full : ∀ M : DB F, known U M ≤ U.length := fun M => List.length_filter_le ..
  cases key U.length with
  | inr h => exact absurd (full (naive P (U.length+1))) (by omega)
  | inl h =>
    obtain ⟨m, hm, q⟩ := h
    exact ⟨m, hm, fun f => ⟨fun h =>
      ((rounds_find_everything P f).mpr h).elim fun k hk => quiet_stays_quiet q k f hk,
      fun h => (rounds_find_everything P f).mp ⟨m, h⟩⟩⟩

/-- Every list of `n` values from `cs`. -/
def tuples (cs : List C) : Nat → List (List C)
  | 0 => [[]]
  | n+1 => cs.flatMap fun c => (tuples cs n).map (c :: ·)

theorem mem_tuples {cs : List C} : ∀ {t : List C}, (∀ c ∈ t, c ∈ cs) →
    t ∈ tuples cs t.length
  | [], _ => .head _
  | c :: t, h => List.mem_flatMap.mpr ⟨c, h c (.head _),
      List.mem_map.mpr ⟨t, mem_tuples fun d hd => h d (.tail _ hd), rfl⟩⟩

/-- **Every safe Datalog program finishes.** -/
theorem datalog_terminates (P : List (VRule C)) (safe : ∀ r ∈ P, SafeRules.Safe r) :
    ∃ n, ∀ f, Holds (ground P) f ↔ naive (ground P) n f := by
  -- the facts there could be: a head's predicate, and values from the program
  let U : List (Fact C) := P.flatMap fun r =>
    (tuples (SafeRules.programConsts P) r.head.args.length).map (r.head.pred, ·)
  have hU : ∀ f, Holds (ground P) f → f ∈ U := by
    intro f h
    have vals := SafeRules.nothing_from_nowhere safe f h
    cases h with
    | rule g hg _ =>
      obtain ⟨r, hr, s, rfl⟩ := hg
      refine List.mem_flatMap.mpr ⟨r, hr, List.mem_map.mpr ⟨_, ?_, rfl⟩⟩
      have := mem_tuples vals
      simpa [Atom.fill] using this
  obtain ⟨n, _, h⟩ := stops U hU
  exact ⟨n, h⟩

end Datalog.Fixpoint
