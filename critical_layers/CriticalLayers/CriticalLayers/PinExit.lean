import CriticalLayers.RegularDecoder
import CriticalLayers.Interiors

/-! A-R2 and the necessity of retaining the diagonal in a regular gap.
Changing just the left endpoint preserves clearance. At r = 1 only the
first pin is lost, with no wall collision on the displayed grid. -/
open Lean.Grind Std RN Unified
namespace CriticalLayers
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
variable {d : Nat}
open Unified.Filtration
variable {S T U : VecD K d → Prop} {W : CutsD K d} {p q x y : VecD K d}
variable {a b r s t u v e : K} {c : VecD K d → K}

namespace Line

def at1 (u : K) : VecD K 1 := fun _ => u

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K] in
theorem axis (x : VecD K 1) (i : Fin 1) : x i = x 0 := by
  have e : i = 0 := by omega
  rw [e]

namespace Exit

def walls (K : Type) [Field K] : CutsD K 1 := fun _ => [0,10]
def both (x : VecD K 1) := 0 ≤ x 0 ∧ x 0 ≤ 10
def right (x : VecD K 1) := 0 < x 0 ∧ x 0 ≤ 10

theorem grid : OnGrid (walls K) both ∧ OnGrid (walls K) right := by
  constructor <;> intro x y h m <;>
    have h₀ := h 0 0 (by simp [walls]) <;>
    have h₁ := h 0 10 (by simp [walls]) <;>
    grind [both,right]

theorem interval : Gap (walls K) 0 5 := by
  refine ⟨by grind,by grind,?_⟩
  intro i a ha b hb lt
  simp [walls] at ha hb
  grind

omit [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] in
theorem box : BoxBoundD (both (K:=K)) := by
  refine ⟨at1 0,at1 10,?_⟩
  intro x m i
  rw [axis x i]
  exact m

theorem shared (complete : CompleteD K) :
    ∃ c : VecD K 1 → K, FieldOf both c ∧ FieldOf right c := by
  obtain ⟨c,f⟩ := field_exists complete (by decide : 0 < 1) box
  refine ⟨c,f,transfer_field f (same_interior ?_ ?_)⟩
  · rintro x ⟨r,pos,m⟩
    have l := m (at1 (x 0 - r/2)) (fun i => by rw [axis x i]; unfold at1; grind)
    have u := m x (fun i => by grind)
    unfold both at l u
    unfold at1 at l
    exact ⟨by grind,u.2⟩
  intro x h
  have u := interior_in h
  unfold right at u
  exact ⟨by grind,u.2⟩

theorem eroded {x : VecD K 1} (n : 0 ≤ r) :
    SafeMargin both r x ↔ r ≤ x 0 ∧ x 0 ≤ 10 - r := by
  constructor
  · intro h
    have a := h (at1 (x 0-r)) (fun i => by rw [axis x i]; unfold at1; grind)
    have b := h (at1 (x 0+r)) (fun i => by rw [axis x i]; unfold at1; grind)
    unfold both at a b
    unfold at1 at a b
    grind
  intro m y near
  have := near 0
  unfold both
  grind

theorem one_component (n : 0 ≤ r) (k : r ≤ 5) :
    ComponentsD (SafeMargin (both (K:=K)) r) 1 := by
  refine ⟨[at1 5],?_,by simp,?_,rfl⟩
  · intro x m
    simp at m
    subst x
    exact (eroded n).mpr (by unfold at1; grind)
  intro x h
  have h' := (eroded n).mp h
  refine ⟨at1 5,by simp,.leg ?_⟩
  intro t l u
  exact (eroded n).mpr (affine_boundsD l u h'.1 k h'.2 (by grind : (5:K) ≤ 10-r))

theorem counterexample (complete : CompleteD K) :
    ¬Collision (walls K) 1 ∧
    (∃ c : VecD K 1 → K, FieldOf both c ∧ FieldOf right c ∧ c (at1 1) = 1) ∧
    SafeMargin (right (K:=K)) 1 (at1 5) ∧ ¬SafeMargin (right (K:=K)) 1 (at1 1) ∧
    ∀ t : K, 0 ≤ t →
      (ArcD (SafeMargin both t) (at1 1) (at1 5) ↔ t ≤ 1) ∧
      (ArcD (SafeMargin right t) (at1 1) (at1 5) ↔ t < 1) := by
  obtain ⟨c,f,g⟩ := shared complete
  have yes : ArcD (SafeMargin (both (K:=K)) 1) (at1 1) (at1 5) := by
    apply PolyD.arc
    apply PolyD.leg
    intro t l k
    apply (eroded (by grind)).mpr
    unfold affineD at1
    grind
  have bad : ¬ SafeMargin (right (K:=K)) 1 (at1 1) := by
    intro m
    have := (m (at1 0) (fun i => by unfold at1; grind)).1
    unfold at1 at this
    grind
  have no : ¬ ArcD (SafeMargin (right (K:=K)) 1) (at1 1) (at1 5) := by
    rintro ⟨γ,m,_,h,_⟩
    apply bad
    rw [← m]
    exact h 0 (by grind) (by grind)
  refine ⟨?_,⟨c,f,g,?_⟩,?_,bad,fun _ n => endpoint_loss f g (by grind) yes no n⟩
  · rintro ⟨i,a,ha,b,hb,l,e⟩
    have := (interval (K:=K)).exclude i a ha b hb l
    grind
  · have l := f.closed_bound (by grind : (0:K) ≤ 1)
      ((eroded (by grind)).mpr (by unfold at1; grind) : SafeMargin both 1 (at1 (1:K)))
    have h : ¬ (1:K) < c (at1 1) := fun m => bad (g.closed_of_lt (by grind) m)
    grind
  intro y h
  have := h 0
  unfold at1 at this
  unfold right
  grind

end Exit
end Line
end CriticalLayers
