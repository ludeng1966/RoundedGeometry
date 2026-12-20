import CriticalLayers.LevelBridge

/-! A single ambient isometry gives compatible identifications at all
radii, including all conventions at zero. -/
open Lean.Grind Std RN Unified
namespace CriticalLayers
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
variable {d : Nat}
open Unified.Filtration
variable {S T U : VecD K d → Prop} {W : CutsD K d} {p q x y : VecD K d}
variable {a b r s t u v e : K} {c : VecD K d → K}
open Wiring Margin Unified.Quotients
variable {F G : VecD K d → VecD K d}

structure Isometry (F G : VecD K d → VecD K d) : Prop where
  left : ∀ x, G (F x) = x
  right : ∀ y, F (G y) = y
  closed : ∀ x y r, ClosedBallD (F x) r (F y) ↔ ClosedBallD x r y
  opened : ∀ x y r, BallD (F x) r (F y) ↔ BallD x r y

omit [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] in
theorem Isometry.symm (h : Isometry F G) : Isometry G F := by
  refine ⟨h.right,h.left,?_,?_⟩
  · intro x y r; rw [← h.closed,h.right,h.right]
  intro x y r; rw [← h.opened,h.right,h.right]

omit [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] in
theorem Isometry.comp {P Q : VecD K d → VecD K d} (h : Isometry F G) (k : Isometry P Q) :
    Isometry (P ∘ F) (G ∘ Q) := by
  constructor <;> intros <;> simp only [Function.comp_apply,k.left,k.right,h.left,h.right,
    h.closed,k.closed,h.opened,k.opened]

omit [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] in
theorem Isometry.continuous (h : Isometry F G) : ContinuousD F :=
  fun x r hr => ⟨r,hr,fun y => (h.opened x y r).mpr⟩

structure Matches (S T : VecD K d → Prop) (F G : VecD K d → VecD K d) : Prop extends
    Isometry F G where
  map : ∀ x, S x ↔ T (F x)

omit [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] in
theorem Matches.symm (h : Matches S T F G) : Matches T S G F :=
  ⟨h.toIsometry.symm,fun x => by rw [h.map,h.right]⟩

omit [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] in
theorem Matches.comp {P Q : VecD K d → VecD K d} (h : Matches S T F G) (k : Matches T U P Q) :
    Matches S U (P ∘ F) (G ∘ Q) :=
  ⟨h.toIsometry.comp k.toIsometry,fun x => (h.map x).trans (k.map (F x))⟩

omit [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] in
theorem Matches.margin (h : Matches S T F G) (r : K) :
    Matches (SafeMargin S r) (SafeMargin T r) F G := by
  refine ⟨h.toIsometry,?_⟩
  intro x
  constructor
  · intro m y near
    exact (h.symm.map y).mpr (m (G y) ((h.closed x (G y) r).mp (by rwa [h.right])))
  exact fun m y near => (h.map y).mpr (m (F y) ((h.closed x y r).mpr near))

omit [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] in
theorem Matches.limit (h : Matches S T F G) (r : K) :
    Matches (SafeOpenD S r) (SafeOpenD T r) F G := by
  refine ⟨h.toIsometry,?_⟩
  intro x
  constructor
  · intro m y near
    exact (h.symm.map y).mpr (m (G y) ((h.opened x (G y) r).mp (by rwa [h.right])))
  exact fun m y near => (h.map y).mpr (m (F y) ((h.opened x y r).mpr near))

omit [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] in
theorem Matches.interior (h : Matches S T F G) : Matches (InteriorD S) (InteriorD T) F G :=
  ⟨h.toIsometry,fun x => exists_congr fun r => and_congr_right fun _ => (h.limit r).map x⟩

omit [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] in
theorem Matches.track (h : Matches S T F G) (m : Mode) (r : K) :
    Matches (m.track S r) (m.track T r) F G := by
  cases m
  · exact h.margin r
  · exact h.interior.margin r
  simp only [Mode.track]
  split
  · exact h
  exact h.limit r

omit [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] in
theorem Matches.arc (h : Matches S T F G) :
    ArcD S p q ↔ ArcD T (F p) (F q) := by
  refine ⟨fun a => a.image h.continuous (fun x => (h.map x).mp),?_⟩
  intro m
  have v := m.image h.symm.continuous (fun x => (h.symm.map x).mp)
  rwa [h.left,h.left] at v

theorem Matches.same (h : Matches S T F G) :
    SameComponentD S p q ↔ SameComponentD T (F p) (F q) := by
  have forward {A B : VecD K d → Prop} {f g : VecD K d → VecD K d}
      (z : Matches A B f g) {u v} (m : SameComponentD A u v) :
      SameComponentD B (f u) (f v) := by
    apply component_image_on m _ (fun x => (z.map x).mp)
    intro x _ e he
    exact ⟨e,he,fun y _ => (z.opened x y e).mpr⟩
  refine ⟨forward h,?_⟩
  intro m
  have z := forward h.symm m
  rwa [h.left,h.left] at z

theorem Matches.counts (h : Matches S T F G) {n : Nat} :
    Components S n ↔ Components T n := by
  have forward {A B : VecD K d → Prop} {f g : VecD K d → VecD K d}
      (z : Matches A B f g) (a : Components A n) : Components B n := by
    refine a.transport (componentClasses _) f (fun x => (z.map x).mp)
      (fun _ _ _ _ => z.same.symm) ?_
    intro y m
    refine ⟨g y,(z.symm.map y).mp m,?_⟩
    rw [z.right]
    exact (componentClasses B).refl _ m
  exact ⟨forward h,forward h.symm⟩

omit [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] in
theorem Matches.clearance (h : Matches S T F G) :
    ClearanceD S x r ↔ ClearanceD T (F x) r := by
  unfold ClearanceD
  exact and_congr_right fun _ => forall_congr' fun u =>
    forall_congr' fun _ => iff_congr ((h.limit u).map x) Iff.rfl

end CriticalLayers
