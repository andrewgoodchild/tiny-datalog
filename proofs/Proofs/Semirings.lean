import Proofs.Basic
/-!
# Lesson 8: what can be computed from provenance afterwards
-/

namespace Datalog.Semirings

/-- The operations only.  The first theorem needs none of the laws. -/
structure Ops (K : Type) where
  zero : K
  one : K
  add : K → K → K
  mul : K → K → K

def Ops.sum (S : Ops K) (l : List K) : K := l.foldr S.add S.zero
def Ops.prod (S : Ops K) (l : List K) : K := l.foldr S.mul S.one

/-- A fact's value after n rounds: its own weight, plus, for every rule
    that derives it, the product of the values of the body. -/
def value [DecidableEq F] (S : Ops K) (P : List (Rule F)) (w : F → K) : Nat → F → K
  | 0 => fun _ => S.zero
  | n+1 => fun f => S.add (w f) (S.sum
      ((P.filter (·.head = f)).map fun r => S.prod (r.body.map (value S P w n))))

structure Hom (S : Ops K) (T : Ops L) (h : K → L) : Prop where
  zero : h S.zero = T.zero
  one : h S.one = T.one
  add : ∀ a b, h (S.add a b) = T.add (h a) (h b)
  mul : ∀ a b, h (S.mul a b) = T.mul (h a) (h b)

/-- **A homomorphism can be applied afterwards**, in every round and on
    every program: evaluating is nothing but adding and multiplying. -/
theorem specialise_later [DecidableEq F] {S : Ops K} {T : Ops L} {h : K → L}
    (hom : Hom S T h) (P : List (Rule F)) (w : F → K) (n : Nat) (f : F) :
    h (value S P w n f) = value T P (h ∘ w) n f := by
  have sum : ∀ l, h (S.sum l) = T.sum (l.map h) := by
    intro l; induction l with
    | nil => exact hom.zero
    | cons a l ih => exact (hom.add ..).trans (congrArg _ ih)
  have prod : ∀ l, h (S.prod l) = T.prod (l.map h) := by
    intro l; induction l with
    | nil => exact hom.one
    | cons a l ih => exact (hom.mul ..).trans (congrArg _ ih)
  induction n generalizing f with
  | zero => exact hom.zero
  | succ n ih =>
    simp only [value, hom.add, sum, List.map_map, Function.comp_def, prod, ih]

def counting : Ops Nat := ⟨0, 1, (· + ·), (· * ·)⟩

/-- `p :- a.` and, twice, `q :- a.` -/
def twoRoutes : List (Rule String) := [⟨"p", ["a"]⟩, ⟨"q", ["a"]⟩, ⟨"q", ["a"]⟩]

/-- **No function at all turns why-provenance into counts**, and the same
    goes for any semiring where adding a value again changes nothing. -/
theorem no_counting_later (S : Ops K) (again : ∀ a b, S.add a (S.add a b) = S.add a b)
    (w : String → K) (hw : w "p" = w "q") :
    ¬ ∃ h : K → Nat, ∀ f, h (value S twoRoutes w 2 f) =
      value counting twoRoutes (fun f => if f = "a" then 1 else 0) 2 f := by
  intro ⟨h, hh⟩
  -- p and q get the same value from S...
  have same : value S twoRoutes w 2 "p" = value S twoRoutes w 2 "q" := by
    simp [value, twoRoutes, Ops.sum, hw, again]
  -- ...but have 1 and 2 derivations
  have hp := hh "p"
  have hq := hh "q"
  rw [same, hq] at hp
  exact absurd hp (by decide)

end Datalog.Semirings
