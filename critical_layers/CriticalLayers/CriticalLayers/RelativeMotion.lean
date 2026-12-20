import CriticalLayers.TargetMotion
import CriticalLayers.ClearanceField

/-! Continuity in a relative domain and simultaneous variation of both
motion parameters. Only the source radius must remain in the open gap. -/
open Lean.Grind Std RN Unified
namespace CriticalLayers
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
variable {d : Nat}
open Unified.Filtration
variable {S T U : VecD K d → Prop} {W : CutsD K d} {p q x y : VecD K d}
variable {a b r s t u v e : K} {c : VecD K d → K}

def ContinuousOnD (S : VecD K d → Prop) (F : VecD K d → VecD K d) :=
  ∀ x, S x → ∀ ρ, 0 < ρ → ∃ e : K, 0 < e ∧ ∀ y, S y → BallD x e y → BallD (F x) ρ (F y)

def JointOn (a b : K) (S : VecD K d → Prop) (R : K → VecD K d → VecD K d) :=
  ∀ u, a ≤ u → u ≤ b → ∀ x, S x → ∀ ρ, 0 < ρ → ∃ e : K, 0 < e ∧
    ∀ v, a ≤ v → v ≤ b → u-e < v → v < u+e →
      ∀ y, S y → BallD x e y → BallD (R u x) ρ (R v y)

variable {F : VecD K d → VecD K d} {R : K → VecD K d → VecD K d}

theorem JointOn.slice (h : JointOn a b S R) (l : a ≤ u) (k : u ≤ b) :
    ContinuousOnD S (R u) := by
  intro x m ρ pos
  obtain ⟨e,he,g⟩ := h u l k x m ρ pos
  exact ⟨e,he,g u l k (by grind) (by grind)⟩

omit [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] in
theorem JointOn.restrict (h : JointOn a b S R) (sub : ∀ x, T x → S x) :
    JointOn a b T R := by
  intro u l k x m ρ pos
  obtain ⟨e,he,g⟩ := h u l k x (sub _ m) ρ pos
  exact ⟨e,he,fun v j z i r y n => g v j z i r y (sub _ n)⟩

omit [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] in
theorem arc_image_on (h : ArcD S p q) (c : ContinuousOnD S F) (sub : ∀ x, S x → T (F x)) :
    ArcD T (F p) (F q) := by
  obtain ⟨f,rfl,rfl,k,v⟩ := h
  refine ⟨fun t => F (f t),rfl,rfl,fun t l u => sub _ (k t l u),?_⟩
  intro t l u r hr
  obtain ⟨e,he,near⟩ := c (f t) (k t l u) r hr
  obtain ⟨η,hη,w⟩ := v t l u e he
  exact ⟨η,hη,fun j a b m n => near _ (k j a b) (w j a b m n)⟩

theorem JointOn.arc (h : JointOn a b S R) (le : a ≤ b) (m : S x)
    (maps : ∀ u, a ≤ u → u ≤ b → T (R u x)) :
    ArcD T (R a x) (R b x) := by
  let v := fun w : K => a+w*(b-a)
  have bounds (w : K) (l : 0 ≤ w) (k : w ≤ 1) : a ≤ v w ∧ v w ≤ b :=
    affine_boundsD l k (by grind) le le (by grind)
  refine ⟨fun w => R (v w) x,?_,?_,fun w l k => maps _ (bounds w l k).1 (bounds w l k).2,?_⟩
  · simp only [show v 0 = a by unfold v; grind]
  · simp only [show v 1 = b by unfold v; grind]
  intro w l k ρ pos
  obtain ⟨e,he,g⟩ := h _ (bounds w l k).1 (bounds w l k).2 x m ρ pos
  obtain ⟨δ,hδ,near⟩ := line_continuousD (d:=1) (fun _ => a) (fun _ => b) w e he
  refine ⟨δ,hδ,?_⟩
  intro j f z left right
  have n : v w-e < v j ∧ v j < v w+e := near j left right 0
  exact g _ (bounds j f z).1 (bounds j f z).2 n.1 n.2 x m (fun i => by grind)

/-- Extrapolate from two *fixed* interior targets. The moving target
is handled separately by the unconditional target estimate. -/
theorem motion_endpoint_joint (g : Gap W a b) (l : a < s) (h : s < b)
    (m : a ≤ u) (n : u ≤ b) (x : VecD K d) (ρ : K) (pos : 0 < ρ) :
    ∃ e : K, 0 < e ∧ ∀ t, a < t → t < b → s-e < t → t < s+e →
      ∀ v, u-e < v → v < u+e → ∀ y, BallD x e y →
        BallD (motionD W s u x) ρ (motionD W t v y) := by
  have mid := align_inside g l h (by grind : a < (s+u)/2) (by grind)
  obtain ⟨r,hr,j⟩ := mid.joint x (ρ/5) (by grind)
  obtain ⟨z,hz,k⟩ := (align_inside g l h l h).joint x (ρ/5) (by grind)
  obtain ⟨w,hw,_,_⟩ := small hr hz
  obtain ⟨e,he,_,_⟩ := small hw (by grind : 0 < ρ/5)
  refine ⟨e,he,?_⟩
  intro t tl th ts st v vu uv y near i
  have A := align_inside g tl th l h
  have one := j t A (by grind) (by grind) y (fun q => by have := near q; grind) i
  have two := k t A (by grind) (by grind) y (fun q => by have := near q; grind) i
  have three := motion_target_bound W t y (u:=u) (v:=v) (e:=e) (by grind) (by grind) i
  rw [motion_extrapolate W s s u]
  rw [motion_extrapolate W t s u] at three
  grind

end CriticalLayers
