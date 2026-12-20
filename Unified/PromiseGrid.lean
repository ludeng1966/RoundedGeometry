import Unified.PromiseManyOne
import Unified.PromiseDepth

/-! Existing rational sample grid, used as an implicit graph. The
vertices and all cube witnesses are describable without sorting,
deduplicating or having to form a list of all safe vertices in memory.
Here lists specify the ranges of bounded quantifiers. -/
open Lean.Grind Std RN
namespace Unified
namespace Rails
namespace Endpoint
namespace Upper

open Wiring
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
variable {V : CutsD Rat 3} {a b : VecD Rat 3}


def checks (V : CutsD Rat 3) (f : VecD Rat 3 → Bool) (a : VecD Rat 3) :=
  (samplePointsD (windowD V a 1)).all fun y =>
    !decide (∀ i, a i - 1 ≤ y i ∧ y i ≤ a i+1) || f y

theorem witness (V : CutsD Rat 3) (a : VecD Rat 3) (x : VecD K 3)
    (b : ClosedBallD (embedPointD a) 1 x) :
    ∃ y ∈ samplePointsD (windowD V a 1),
      SameCellD (embedCutsD V) x (embedPointD y) ∧ ClosedBallD a 1 y := by
  obtain ⟨y,hy,h⟩ := rational_sampleD (windowD V a 1) x
  have cmp (i) : SameBand
      ((embedPointD a i-1)::(embedPointD a i+1)::embedCutsD V i)
      (x i) (embedPointD y i) := by
    have m := h i
    simp only [windowD,embedCutsD,List.map_cons,rat_subD,← rationalLineD.add,rat_oneD] at m
    exact m
  refine ⟨y,hy,fun i z hz => cmp i z (by simp [hz]),?_⟩
  apply (closed_liftD (K:=K) a y 1).mp
  rw [rat_oneD]
  intro i
  have := cmp i _ (List.mem_cons_self ..)
  have := cmp i _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have := b i
  grind

theorem checks_iff (g : Program 3) (a : VecD Rat 3) :
    checks g.diagram.cuts g.diagram.test a = true ↔
      SafeMargin g.Region (1:K) (embedPointD a) := by
  rw [← Program.semantics]
  simp only [checks,List.all_eq_true,Bool.or_eq_true,Bool.not_eq_true',decide_eq_false_iff_not]
  have r := g.diagram.realizes (K:=K)
  constructor
  · intro l x b
    obtain ⟨y,m,c,u⟩ := witness g.diagram.cuts a x b
    exact g.diagram.grid _ _ c.symm ((r y).mp ((l y m).resolve_left (fun n => n u)))
  intro s y _
  by_cases b : ClosedBallD a 1 y
  · have v := (closed_liftD (K:=K) a y 1).mpr b
    rw [rat_oneD] at v
    exact .inr ((r y).mpr (s _ v))
  exact .inl b

def walls (g : Program 3) := shiftedD g.diagram.cuts 1
def vertices (I : Instance) := I.source :: I.target :: samplePointsD (walls I.body)
def allowed (I : Instance) :=
  (vertices I).filter (checks I.body.diagram.cuts I.body.diagram.test)
def edge (I : Instance) := adjTestD (walls I.body)

theorem grid (g : Program 3) :
    OnGrid (embedCutsD (walls g)) (SafeMargin g.Region (1:K)) := by
  have k := g.diagram.grid (K:=K) |>.closed_grid ((rat_nonnegD (K:=K) 1).mpr (by decide))
  rw [← shift_liftD,rat_oneD,Program.semantics] at k
  exact k

theorem allowed_safe {I : Instance} (m : a ∈ allowed I) :
    SafeMargin I.body.Region (1:K) (embedPointD a) :=
  (checks_iff _ _).mp (List.mem_filter.mp m).2

theorem visit_iff (complete : CompleteD K) (I : Instance)
    (ma : I.source ∈ allowed I) (mb : I.target ∈ allowed I) :
    I.target ∈ Flood.visit (edge I) (allowed I).length [I.source] (allowed I) ↔
      I.R (1:K) := by
  have g := grid (K:=K) I.body
  have total (x) (sx : SafeMargin I.body.Region (1:K) x) :
      ∃ z ∈ allowed I, SameCellD (embedCutsD (walls I.body)) x (embedPointD z) := by
    obtain ⟨z,m,c⟩ := rational_sampleD (walls I.body) x
    exact ⟨z,List.mem_filter.mpr ⟨by simp [vertices,m],(checks_iff _ _).mpr (g _ _ c sx)⟩,c⟩
  rw [Instance.R,Spectrum,and_iff_right (by grind)]
  exact visit_classD complete g (allowed I) (fun _ h => allowed_safe h) total ma mb

theorem sq_iff (complete : CompleteD K) (I : Instance) {d : Nat}
    (size : (vertices I).length ≤ 2^d) :
    Sq (allowed I) (edge I) d I.source I.target ↔ I.R (1:K) := by
  constructor
  · intro h
    let S := SafeMargin I.body.Region (1:K)
    refine ⟨by grind,PolyD.arc (h.sound (R:=fun x y => PolyD S (embedPointD x) (embedPointD y))
      (fun _ m => .point (allowed_safe m)) ?_ (fun a b => .join a b))⟩
    exact fun x m y n e => adjacent_legD (grid _) x y (allowed_safe m) (allowed_safe n) e
  intro r
  have ma : I.source ∈ allowed I :=
    List.mem_filter.mpr ⟨by simp [vertices],(checks_iff _ _).mpr r.2.ends.1⟩
  have mb : I.target ∈ allowed I :=
    List.mem_filter.mpr ⟨by simp [vertices],(checks_iff _ _).mpr r.2.ends.2⟩
  exact flood_sq ((visit_iff complete I ma mb).mpr r) ma
    (Nat.le_trans (List.length_filter_le _ _) size)

end Upper

end Endpoint
end Rails
end Unified
