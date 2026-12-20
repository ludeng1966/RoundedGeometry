import Unified.PromiseRawPoints

/-! The lower-limit and strict-margin predicates use the same indexed
windows. False means an open unit cube in the original union. True
means a closed unit cube in the interior of the union. -/
open Lean.Grind Std RN
namespace Unified
namespace Rails
namespace Endpoint
namespace Classify
open Wiring Bits Upper
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
variable {I : Instance} {s : Stream} {a b : VecD Rat 3} {i j d : Nat}

def sideCheck (q : Bool) (g : Program 3) (a : VecD Rat 3) :=
  let v := cube g a
  every (fun k =>
    let y := v.fetch k
    !inTestD q a 1 y || (if q then insideCell g y else g.diagram.test y)) v.size

def sideRegion (q : Bool) (g : Program 3) : VecD K 3 → Prop :=
  if q then SafeMargin (InteriorD g.Region) 1 else SafeOpenD g.Region 1

theorem side_grid (q : Bool) (g : Program 3) :
    OnGrid (embedCutsD (walls g)) (sideRegion (K:=K) q g) := by
  have h := g.diagram.grid (K:=K)
  rw [Program.semantics] at h
  cases q
  · have k := h.open_grid ((rat_positiveD (K:=K) 1).mpr (by decide))
    rw [← shift_liftD,rat_oneD] at k
    exact k
  have k := h.strict_grid ((rat_nonnegD (K:=K) 1).mpr (by decide))
  rw [← shift_liftD,rat_oneD] at k
  exact k

theorem open_witness (V : CutsD Rat 3) (a : VecD Rat 3) (x : VecD K 3)
    (b : BallD (embedPointD a) 1 x) :
    ∃ y ∈ samplePointsD (windowD V a 1),
      SameCellD (embedCutsD V) x (embedPointD y) ∧ BallD a 1 y := by
  obtain ⟨y,hy,h⟩ := rational_sampleD (windowD V a 1) x
  have cmp (i) : SameBand
      ((embedPointD a i-1)::(embedPointD a i+1)::embedCutsD V i)
      (x i) (embedPointD y i) := by
    have m := h i
    simp only [windowD,embedCutsD,List.map_cons,rat_subD,← rationalLineD.add,rat_oneD] at m
    exact m
  refine ⟨y,hy,fun i z hz => cmp i z (by simp [hz]),?_⟩
  apply (ball_liftD (K:=K) a y 1).mp
  rw [rat_oneD]
  intro i
  have := cmp i _ (List.mem_cons_self ..)
  have := cmp i _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have := b i
  grind

theorem side_list (q : Bool) (g : Program 3) (a : VecD Rat 3) :
    sideCheck q g a =
      (samplePointsD (windowD g.diagram.cuts a 1)).all (fun y =>
        !inTestD q a 1 y || (if q then insideCell g y else g.diagram.test y)) :=
  every_view (cube_spec g a) (fun y =>
    !inTestD q a 1 y || (if q then insideCell g y else g.diagram.test y))

theorem side_correct (q : Bool) (g : Program 3) :
    RealizesD (sideCheck q g) (sideRegion (K:=K) q g) := by
  have u := g.diagram.grid (K:=K)
  have r := g.diagram.realizes (K:=K)
  rw [Program.semantics] at u r
  intro p
  rw [side_list]
  cases q
  · simp only [List.all_eq_true,Bool.or_eq_true,Bool.not_eq_true',inTestD,Bool.false_eq_true,
      ite_false,decide_eq_false_iff_not,sideRegion]
    constructor
    · intro l x b
      obtain ⟨y,m,c,w⟩ := open_witness g.diagram.cuts p x b
      exact u _ _ c.symm ((r y).mp ((l y m).resolve_left (fun z => z w)))
    intro a y _
    by_cases h : BallD p 1 y
    · have v := (ball_liftD (K:=K) p y 1).mpr h
      rw [rat_oneD] at v
      exact .inr ((r y).mpr (a _ v))
    exact .inl h
  simp only [List.all_eq_true,Bool.or_eq_true,Bool.not_eq_true',inTestD,ite_true,
    decide_eq_false_iff_not,sideRegion]
  have d := interior_exact g (K:=K)
  constructor
  · intro l x b
    obtain ⟨y,m,c,w⟩ := witness g.diagram.cuts p x b
    exact u.interior _ _ c.symm ((d y).mp ((l y m).resolve_left (fun z => z w)))
  intro a y _
  by_cases h : ClosedBallD p 1 y
  · have v := (closed_liftD (K:=K) p y 1).mpr h
    rw [rat_oneD] at v
    exact .inr ((d y).mpr (a _ v))
  exact .inl h

end Classify


end Endpoint
end Rails
end Unified
