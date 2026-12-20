import GeometryCore.Cubes
import ComponentCount

open Lean.Grind Std RN Wiring
namespace Margin
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
variable {d : Nat} {S T : VecD K d → Prop} {x y z : VecD K d} {e r t : K} {σ : Bool}

theorem componentClasses (S : VecD K d → Prop) : Classes S (SameComponentD S) := by
  refine ⟨fun x h => ?_,fun a => a.flipped,fun a b => a.trans b⟩
  exact ⟨fun u => u=x,rfl,rfl,by rintro u rfl; exact h,by rintro _ _ rfl rfl _ _; rfl⟩

def Components (S : VecD K d → Prop) := Count S (SameComponentD S)
theorem components_unique {a b : Nat} (h : Components S a) (g : Components S b) : a=b :=
  h.unique (componentClasses _) g

/-- The track is chosen after the union, before erosion. -/
def Erode (S : VecD K d → Prop) (interior : Bool) (e : K) :=
  SafeMargin (if interior then InteriorD S else S) e

theorem Erode.inSet (he : 0 ≤ e) (h : Erode S σ e x) : S x := by
  have a := h x (fun _ => by grind)
  split at a
  · exact (metricD K d).centre _ _ a
  exact a

theorem zero_original (S : VecD K d → Prop) : Erode S false 0 = S := by
  funext x
  apply propext
  refine ⟨Erode.inSet (by grind),?_⟩
  intro h y g
  rwa [show y=x by funext i; have := g i; grind]
theorem zero_inside (S : VecD K d → Prop) : Erode S true 0 = InteriorD S :=
  zero_original (InteriorD S)

theorem strict_room (h : SafeMargin S r x) (u : e < r) (σ : Bool) : Erode S σ e x := by
  intro y q
  split
  · refine ⟨r-e,by grind,?_⟩
    intro z b
    exact h z fun i => by have := q i; have := b i; grind
  exact h y fun i => by have := q i; grind

theorem open_box {l u : VecD K d} (c : ∀ i, l i < x i ∧ x i < u i)
    (a : ∀ z, (∀ i, l i < z i ∧ z i < u i) → S z) : InteriorD S x := by
  obtain ⟨r,p,h⟩ := finite_radius (fun i => x i-l i) (by intro i; have := c i; grind)
  obtain ⟨s,q,m⟩ := finite_radius (fun i => u i-x i) (by intro i; have := c i; grind)
  by_cases n : r ≤ s
  · exact ⟨r,p,fun y b => a y fun i => by have := h i; have := m i; have := b i; grind⟩
  exact ⟨s,q,fun y b => a y fun i => by have := h i; have := m i; have := b i; grind⟩

def BoxBetween (x y z : VecD K d) :=
  ∀ i, (x i ≤ z i ∧ z i ≤ y i) ∨ (y i ≤ z i ∧ z i ≤ x i)

theorem between_line (x y : VecD K d) (l : 0 ≤ t) (u : t ≤ 1) :
    BoxBetween x y (affineD x y t) := by
  intro i
  by_cases g : x i ≤ y i
  · have h := OrderedRing.mul_nonneg l (show 0 ≤ y i-x i by grind)
    have k := OrderedRing.mul_nonneg (show 0 ≤ 1-t by grind) (show 0 ≤ y i-x i by grind)
    rw [subMulD,Semiring.one_mul] at k
    left; unfold affineD; grind
  have h := OrderedRing.mul_nonneg l (show 0 ≤ x i-y i by grind)
  have k := OrderedRing.mul_nonneg (show 0 ≤ 1-t by grind) (show 0 ≤ x i-y i by grind)
  rw [subMulD,Semiring.one_mul] at k
  have eq : t*(y i-x i) = -(t*(x i-y i)) := by grind
  right; unfold affineD; grind

end Margin
