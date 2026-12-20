import Unified.Reports
import RN32Proof.PinMotion

/-!
Between collision radii the wall motion trivializes the entire family.
Joint continuity is proved in both directions.  The radius itself is the
parameter, so this statement also covers the case of a singleton interval.
-/
open Lean.Grind Std
namespace Unified
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
open RN Wiring
variable {d : Nat}

open Margin
namespace Filtration
variable {S T : VecD K d → Prop} {W : CutsD K d} {p q : VecD K d}
variable {s t u r : K} {n : Nat}

def Joint (s t : K) (F : K → VecD K d → VecD K d) :=
  ∀ u, s ≤ u → u ≤ t → ∀ x ρ, 0 < ρ → ∃ e : K, 0 < e ∧
    ∀ v, s ≤ v → v ≤ t → u-e < v → v < u+e →
      ∀ y, BallD x e y → BallD (F u x) ρ (F v y)

/-- A closed interval with no collision of oppositely moving walls. -/
structure Regular (W : CutsD K d) (s t : K) : Prop where
  positive : 0 < s
  ordered : s ≤ t
  clear : ClearIntervalD W s t

variable (h : Regular W s t)
include h

theorem Regular.align (lo : s ≤ u) (hi : u ≤ t) (a : s ≤ r) (b : r ≤ t) :
    AlignedD W u r := h.clear.align h.positive lo hi a b

theorem Regular.endpoints : AlignedD W s t :=
  h.align (by grind) h.ordered h.ordered (by grind)

theorem Regular.source (a : s ≤ r) (b : r ≤ t) : Joint s t (fun u => motionD W u r) := by
  intro u lo hi x ρ pos
  obtain ⟨e,he,g⟩ := (h.align lo hi a b).joint x ρ pos
  exact ⟨e,he,fun v l k => g v (h.align l k lo hi)⟩

theorem Regular.target (a : s ≤ r) (b : r ≤ t) : Joint s t (fun u => motionD W r u) := by
  intro u lo hi x ρ pos
  have A := h.align a b lo hi
  obtain ⟨e,he,g⟩ := A.continuous x (ρ/2) (by grind)
  obtain ⟨δ,hd,le,lr⟩ : ∃ δ : K, 0 < δ ∧ δ ≤ e ∧ δ ≤ ρ/2 := by
    by_cases eq : e ≤ ρ/2
    · exact ⟨e,he,by grind,eq⟩
    exact ⟨ρ/2,by grind,by grind,by grind⟩
  refine ⟨δ,hd,?_⟩
  intro v l k vl vh y near i
  have first := g y (fun j => by have := near j; grind) i
  have B := h.align lo hi l k
  have second := B.control (motionD W r u y) (δ:=δ) (by grind) (by grind) i
  rw [A.comp B] at second
  grind

/-- A single ambient isotopy transports all three topological conventions.
Its inverse is jointly continuous too. -/
theorem Regular.trivialize (g : OnGrid W S) (a : s ≤ r) (b : r ≤ t) :
    Joint s t (fun u => motionD W u r) ∧ Joint s t (motionD W r) ∧
    motionD W r r = id ∧ ∀ u, s ≤ u → u ≤ t →
      HomeomorphismD (motionD W u r) (motionD W r u) ∧
      ∀ x, (SafeMargin S u x ↔ SafeMargin S r (motionD W u r x)) ∧
        (SafeMargin (InteriorD S) u x ↔ SafeMargin (InteriorD S) r (motionD W u r x)) ∧
        (SafeOpenD S u x ↔ SafeOpenD S r (motionD W u r x)) := by
  have := h.positive
  exact ⟨h.source a b,h.target a b,funext (motion_idD W r),fun u l k =>
    grid_homeomorphismD g (h.align l k a b) (by grind) (by grind)⟩

omit h

/-- A homotopy, with the parameter varying on the actual interval [s,t].
Continuity holds on the full ambient space, the image condition on S. -/
def Homotopy (s t : K) (S T : VecD K d → Prop) (f g : VecD K d → VecD K d) :=
  ∃ H : K → VecD K d → VecD K d, Joint s t H ∧ H s = f ∧ H t = g ∧
    ∀ u, s ≤ u → u ≤ t → ∀ x, S x → T (H u x)

variable {f g : VecD K d → VecD K d}

theorem Homotopy.arc (H : Homotopy s t S T f g) (st : s ≤ t) (m : S p) :
    ArcD T (f p) (g p) := by
  obtain ⟨H,C,rfl,rfl,inT⟩ := H
  let v := fun w : K => s+w*(t-s)
  have bounds (w : K) (l : 0 ≤ w) (b : w ≤ 1) : s ≤ v w ∧ v w ≤ t :=
    affine_boundsD l b (by grind) st st (by grind)
  refine ⟨fun w => H (v w) p,?_,?_,fun w l b => inT _ (bounds w l b).1 (bounds w l b).2 _ m,?_⟩
  · simp only [show v 0 = s by unfold v; grind]
  · simp only [show v 1 = t by unfold v; grind]
  intro w l b ρ pos
  obtain ⟨e,he,control⟩ := C _ (bounds w l b).1 (bounds w l b).2 p ρ pos
  obtain ⟨δ,hδ,near⟩ := line_continuousD (d:=1) (fun _ => s) (fun _ => t) w e he
  refine ⟨δ,hδ,?_⟩
  intro j a z left right
  have n : v w-e < v j ∧ v j < v w+e := near j left right 0
  exact control _ (bounds j a z).1 (bounds j a z).2 n.1 n.2 p (fun i => by grind)

end Filtration
end Unified
