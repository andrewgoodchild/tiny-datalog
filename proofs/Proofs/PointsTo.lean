/-!
# Lesson 21: the analysis misses nothing the program can do
-/

namespace Datalog.PointsTo

/-- The facts of callgraph.dl.  V is variables, H allocation sites. -/
structure Code (V H Ty Name M : Type) where
  alloc : V → H → Prop
  assign : V → V → Prop
  vcall : V → Name → V → Prop          -- receiver, method name, result
  heapType : H → Ty
  method : Ty → Name → M → Prop
  returns : M → V → Prop

variable {V H Ty Name M : Type}

/-- The rules of callgraph.dl, with `calls` unfolded. -/
inductive Pt (C : Code V H Ty Name M) : V → H → Prop
  | alloc : C.alloc v h → Pt C v h
  | assign : C.assign v w → Pt C w h → Pt C v h
  | call : C.vcall recv name x → Pt C recv h → C.method (C.heapType h) name m →
      C.returns m r → Pt C r h' → Pt C x h'

/-- A real object: the site that made it, and which one of the many it
    made.  A state says what each variable holds. -/
abbrev State (V H : Type) := V → Option (H × Nat)

def set [DecidableEq V] (s : State V H) (v : V) (o : Option (H × Nat)) : State V H :=
  fun w => if w = v then o else s w

/-- Running: any statement may run next, any number of times.  That
    includes every order a real run could take. -/
inductive Run [DecidableEq V] (C : Code V H Ty Name M) : State V H → Prop
  | start : Run C fun _ => none
  | alloc : Run C s → C.alloc v h → (k : Nat) → Run C (set s v (some (h, k)))
  | assign : Run C s → C.assign v w → Run C (set s v (s w))
  | call : Run C s → C.vcall recv name x → s recv = some (h, k) →
      C.method (C.heapType h) name m → C.returns m r → Run C (set s x (s r))

/-- **Soundness**: whatever a variable holds in some run, the analysis
    says it may hold. -/
theorem sound [DecidableEq V] {C : Code V H Ty Name M} {s : State V H} (run : Run C s) :
    ∀ v h k, s v = some (h, k) → Pt C v h := by
  induction run with
  | start => exact fun _ _ _ e => nomatch e
  | alloc _ a k ih =>
    intro w h k e
    simp only [set] at e
    split at e
    · rename_i eq; cases e; exact eq ▸ .alloc a
    · exact ih w h k e
  | assign _ a ih =>
    intro w h k e
    simp only [set] at e
    split at e
    · rename_i eq; exact eq ▸ .assign a (ih _ h k e)
    · exact ih w h k e
  | call _ c recv m r ih =>
    intro w h k e
    simp only [set] at e
    split at e
    · rename_i eq; exact eq ▸ .call c (ih _ _ _ recv) m r (ih _ h k e)
    · exact ih w h k e

end Datalog.PointsTo
