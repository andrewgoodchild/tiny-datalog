/-!
# Lesson 6: "for all", said with "there is"
-/

namespace Datalog.ForAll

/-- "All of them are good" is "there is not one that is not good". -/
theorem all_iff_no_exception (D Good : A → Prop) :
    (∀ x, D x → Good x) ↔ ¬ ∃ x, D x ∧ ¬ Good x :=
  ⟨fun h ⟨x, d, n⟩ => n (h x d),
   fun h x d => Classical.byContradiction fun n => h ⟨x, d, n⟩⟩

/-! ## The hard case: record types, which may contain themselves -/

variable {T L : Type} (field : T → L → T → Prop) (clash : T → T → Prop)

/-- `nsub(S, T)`: a finite reason why S is not a subtype of T.  `clash`
    is what the first four rules of record-subtyping.dl find at once. -/
inductive Nsub : T → T → Prop
  | clash : clash s t → Nsub s t
  | field : field t f t' → field s f s' → Nsub s' t' → Nsub s t

/-- A relation that could be "subtype of": it has no clash, and it
    relates the types of every shared field. -/
def Fits (R : T → T → Prop) : Prop :=
  ∀ s t, R s t → ¬ clash s t ∧
    ∀ f s' t', field s f s' → field t f t' → R s' t'

/-- `not nsub` is such a relation... -/
theorem sub_fits : Fits field clash fun s t => ¬ Nsub field clash s t :=
  fun _ _ h => ⟨fun c => h (.clash c), fun _ _ _ hs ht n => h (.field ht hs n)⟩

/-- ...and the largest one: whatever could be a subtype, is. -/
theorem sub_greatest {R : T → T → Prop} (hR : Fits field clash R) :
    ∀ s t, R s t → ¬ Nsub field clash s t := by
  intro s t r n
  induction n with
  | clash c => exact (hR _ _ r).1 c
  | field ht hs _ ih => exact ih ((hR _ _ r).2 _ _ _ hs ht)

end Datalog.ForAll
