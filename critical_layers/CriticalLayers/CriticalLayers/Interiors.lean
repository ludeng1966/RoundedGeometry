import CriticalLayers.Recovery

/-! What the clearance field remembers, independently of rounding. -/
open Lean.Grind Std RN Unified
namespace CriticalLayers
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
variable {d : Nat}
open Unified.Filtration
variable {S T U : VecD K d → Prop} {W : CutsD K d} {p q x y : VecD K d}
variable {a b r s t u v e : K} {c : VecD K d → K}

theorem interior_in (h : InteriorD S x) : S x := (metricD K d).centre _ S h

theorem interior_of_eq (le : ∀ x, InteriorD S x → T x) :
    ∀ x, InteriorD S x → InteriorD T x := by
  rintro x ⟨r,hr,k⟩
  exact ⟨r,hr,fun y v => le _ (ball_interiorD k y v)⟩

theorem same_interior (a : ∀ x, InteriorD S x → T x) (b : ∀ x, InteriorD T x → S x) :
    InteriorD S = InteriorD T :=
  funext fun _ => propext ⟨interior_of_eq a _,interior_of_eq b _⟩

theorem limit_of_interior (eq : InteriorD S = InteriorD T) (r : K) :
    SafeOpenD S r = SafeOpenD T r := by
  have sub {A B : VecD K d → Prop} (e : InteriorD A = InteriorD B)
      {x} (h : SafeOpenD A r x) : SafeOpenD B r x := by
    intro y m
    apply interior_in
    rw [← e]
    exact ball_interiorD h y m
  exact funext fun _ => propext ⟨sub eq,sub eq.symm⟩

theorem interiors_from_field (f : FieldOf S c) (complete : CompleteD K)
    (x : VecD K d) : InteriorD S x ↔ 0 < c x := by
  have h := f.strict_iff (x:=x) complete (by grind : (0:K) ≤ 0)
  rwa [safe_zeroD] at h

theorem transfer_field (f : FieldOf S c) (eq : InteriorD S = InteriorD T) : FieldOf T c := by
  intro x
  refine ⟨(f x).1,?_⟩
  intro r hr
  rw [← limit_of_interior eq]
  exact (f x).2 _ hr

theorem distance_iff_interior {c' : VecD K d → K} (complete : CompleteD K)
    (f : FieldOf S c) (f' : FieldOf T c') : c = c' ↔ InteriorD S = InteriorD T := by
  constructor
  · rintro rfl
    exact funext fun x => propext ((interiors_from_field f complete x).trans
      (interiors_from_field f' complete x).symm)
  intro eq
  exact (transfer_field f eq).unique f'

theorem bad_closure_iff (S : VecD K d → Prop) (x : VecD K d) :
    (metricD K d).closure (fun z => ¬S z) x ↔ ¬ InteriorD S x := by
  rw [closure_iff]
  constructor
  · rintro d ⟨e,p,g⟩
    obtain ⟨y,k,w⟩ := d e p
    exact w (g y k)
  intro ne r hr
  exact Classical.byContradiction fun no => ne ⟨r,hr,fun y m =>
    Classical.byContradiction (fun n => no ⟨y,m,n⟩)⟩

theorem same_bad_closure (eq : InteriorD S = InteriorD T) :
    (metricD K d).closure (fun z => ¬S z) = (metricD K d).closure (fun z => ¬T z) := by
  funext x
  apply propext
  rw [bad_closure_iff,bad_closure_iff,eq]

end CriticalLayers
