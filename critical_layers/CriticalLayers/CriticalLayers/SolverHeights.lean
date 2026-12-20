import CriticalLayers.AllRadii
import CriticalLayers.PhysicalStation

/-! Splitting a solver output into a numerical height and its bit.
None has height zero and bit false. The height is already determined
by the field. An attained zero remains different from no path. -/
open Lean.Grind Std RN Unified
namespace CriticalLayers
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
variable {d : Nat}
open Unified.Filtration
variable {S T U : VecD K d → Prop} {W : CutsD K d} {p q x y : VecD K d}
variable {a b r s t u v e : K} {c : VecD K d → K}
open Station
namespace FiltrationCode
namespace Solver
variable {n : Nat} {i j k : Fin n}

abbrev Answer := Option (Rat × Bool)
abbrev Table (n : Nat) := Fin n → Fin n → Answer
abbrev Heights (n : Nat) := Fin n → Fin n → Rat

def value : Answer → Rat
  | none => 0
  | some (u,_) => u

def hit : Answer → Bool
  | none => false
  | some (_,b) => b

def restore (u : Rat) (b : Bool) : Answer :=
  if u=0 ∧ b=false then none else some (u,b)

def heights (T : Table n) : Heights n := fun i j => value (T i j)

variable {o o' : Answer}

theorem nonnegative (h : AnswerSpecD S p q o) : 0 ≤ ratLineD (K:=K) (value o) := by
  cases o with
  | none => rw [value,rationalLineD.zero]; grind
  | some z => exact h.1.nonneg

theorem at_height (h : AnswerSpecD S p q o) :
    hit o = true ↔ ArcD (SafeMargin S (ratLineD (value o))) p q := by
  cases o with
  | none =>
    rw [value,rationalLineD.zero,safe_zeroD]
    exact iff_of_false (by decide) h
  | some z => exact h.2

theorem upper (h : AnswerSpecD S p q o) (n0 : 0 ≤ r) (w : ArcD (SafeMargin S r) p q) :
    r ≤ ratLineD (value o) := by
  cases o with
  | none =>
    have a := w.down n0
    rw [safe_zeroD] at a
    exact False.elim (h a)
  | some z => exact h.1.upper r n0 w

theorem recover_answer (h : AnswerSpecD S p q o) : restore (value o) (hit o) = o := by
  cases o with
  | none => simp [value,hit,restore]
  | some z =>
    obtain ⟨u,b⟩ := z
    unfold restore
    split
    · next e =>
      have l : u = 0 := e.1
      have m : b = false := e.2
      have c := h.2
      rw [l,rationalLineD.zero,safe_zeroD] at c
      have := c.mpr h.1.zero
      grind
    rfl

theorem above_iff (complete : CompleteD K) (f : FieldOf S c) (h : AnswerSpecD S p q o)
    (n0 : 0 ≤ r) : ArcD (fun x => r < c x) p q ↔ r < ratLineD (value o) := by
  have e : (fun x => r < c x) = SafeMargin (InteriorD S) r :=
    funext fun x => propext (f.strict_iff complete n0).symm
  rw [e]
  cases o with
  | none =>
    rw [value,rationalLineD.zero]
    refine iff_of_false ?_ (by grind)
    intro w
    obtain ⟨u,l,z⟩ := (arc_thickening_iffD complete n0).mp w
    have a := z.down (by grind : 0 ≤ u)
    rw [safe_zeroD] at a
    exact h a
  | some z => exact h.1.strict complete n0

theorem weak_height (complete : CompleteD K) (grid : OnGrid W S) (box : BoxBoundD S)
    (f : FieldOf S c) (h : AnswerSpecD S p q o) :
    ArcD (fun x => ratLineD (value o) ≤ c x) p q := by
  by_cases pos : 0 < ratLineD (K:=K) (value o)
  · have e : (fun x => ratLineD (value o) ≤ c x) = SafeOpenD S (ratLineD (value o)) :=
      funext fun x => propext (f.limit_iff pos).symm
    rw [e]
    cases o with
    | none => rw [value,rationalLineD.zero] at pos; grind
    | some z => exact (h.1.limit complete grid box pos).mpr (le_refl _)
  apply PolyD.arc
  apply PolyD.leg
  intro t l k
  have := (f (affineD p q t)).1
  grind

theorem height_unique (complete : CompleteD K) (f : FieldOf S c) (g : FieldOf T c)
    (h : AnswerSpecD S p q o) (k : AnswerSpecD T p q o') : value o = value o' := by
  have a := (above_iff complete f h (nonnegative h)).symm.trans
    (above_iff complete g k (nonnegative h))
  have b := (above_iff complete f h (nonnegative k)).symm.trans
    (above_iff complete g k (nonnegative k))
  have i := rat_ltD (K:=K) (value o) (value o')
  have j := rat_ltD (K:=K) (value o') (value o)
  grind

def answers (P : Program d) (pins : Fin n → VecD Rat d) : Table n :=
  fun i j => P.diagram.solve (pins i) (pins j)

theorem same_heights (complete : CompleteD K) (dim : 0 < d) (P Q : Program d)
    (pins : Fin n → VecD Rat d) (f : FieldOf P.Region c) (g : FieldOf Q.Region c) :
    heights (answers P pins) = heights (answers Q pins) := by
  funext i j
  exact height_unique complete f g (P.correct complete dim (pins i) (pins j))
    (Q.correct complete dim _ _)

end Solver
end FiltrationCode
end CriticalLayers
