import RN32Proof.NearestContact
import Unified.ComponentMaps

/-! Clearance is a globally specified function. It vanishes outside
the set. No closedness hypothesis is imposed on the safe set. -/
open Lean.Grind Std RN Unified
namespace CriticalLayers
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
variable {d : Nat}
open Unified.Filtration
variable {S T U : VecD K d → Prop} {W : CutsD K d} {p q x y : VecD K d}
variable {a b r s t u v e : K} {c : VecD K d → K}

def FieldOf (S : VecD K d → Prop) (c : VecD K d → K) := ∀ x, ClearanceD S x (c x)

theorem field_exists (complete : CompleteD K) (dim : 0 < d) (box : BoxBoundD S) :
    ∃ c, FieldOf S c := by
  let h := clearance_existsD complete dim box
  exact ⟨fun x => Classical.choose (h x),fun x => Classical.choose_spec (h x)⟩

theorem FieldOf.unique (f : FieldOf S c) {g : VecD K d → K} (h : FieldOf S g) : c = g :=
  funext fun x => (f x).unique (h x)

theorem FieldOf.strict_iff (f : FieldOf S c) (complete : CompleteD K) (n : 0 ≤ r) :
    SafeMargin (InteriorD S) r x ↔ r < c x := (f x).strict complete n

omit [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] in
theorem FieldOf.limit_iff (f : FieldOf S c) (pos : 0 < r) :
    SafeOpenD S r x ↔ r ≤ c x := (f x).2 _ pos

theorem FieldOf.closed_bound (f : FieldOf S c) (n : 0 ≤ r) (h : SafeMargin S r x) :
    r ≤ c x := (((f x).closed n).mp h).1

theorem FieldOf.closed_of_lt (f : FieldOf S c) (n : 0 ≤ r) (h : r < c x) :
    SafeMargin S r x := ((f x).closed n).mpr ⟨by grind,by grind⟩

theorem small (ha : 0 < a) (hb : 0 < b) : ∃ r : K, 0 < r ∧ r ≤ a ∧ r ≤ b := by
  by_cases h : a ≤ b
  · exact ⟨a,ha,by grind⟩
  exact ⟨b,hb,by grind⟩

theorem shrink_ball (pos : 0 < r) (near : BallD x r y) :
    ∃ v, 0 ≤ v ∧ v < r ∧ ClosedBallD x v y := by
  obtain ⟨u,hu,h⟩ := finite_radius (fun i => y i-(x i-r)) (by intro i; have := near i; grind)
  obtain ⟨t,ht,k⟩ := finite_radius (fun i => x i+r-y i) (by intro i; have := near i; grind)
  obtain ⟨z,hz,_,_⟩ := small hu ht
  obtain ⟨e,_,_,_⟩ := small hz pos
  exact ⟨r-e,by grind,by grind,fun i => by have := h i; have := k i; grind⟩

theorem FieldOf.lip (f : FieldOf S c) (n : 0 ≤ e) (near : ClosedBallD x e y) :
    c x-c y ≤ e ∧ c y-c x ≤ e := (f x).lipschitz (f y) n near

theorem FieldOf.field_continuous (f : FieldOf S c) (pos : 0 < e) (near : BallD x e y) :
    c x-e < c y ∧ c y < c x+e := by
  obtain ⟨v,n,_,h⟩ := shrink_ball pos near
  have := f.lip n h
  grind

theorem align_inside (g : Gap W a b) (l : a < s) (h : s < b) (p : a < t) (q : t < b) :
    AlignedD W s t := by
  by_cases k : s ≤ t
  · exact (g.regular l k q).endpoints
  exact (g.regular p (by grind : t ≤ s) h).endpoints.symm

end CriticalLayers
