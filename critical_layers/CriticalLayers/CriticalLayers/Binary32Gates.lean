import CriticalLayers.Binary32Ranks

/-! These exhaustive cases partition real input intervals at genuine
binary32 midpoints. The horizontal range includes the phase control. -/
open Lean.Grind Std RN Unified
namespace CriticalLayers
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
variable {d : Nat}
open Wiring
namespace Station
attribute [local instance] Semiring.natCast Ring.intCast
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

def XResult (x : K) (j : Int) :=
  freeX.Has j ∧ (low.Has j ↔ x < 6) ∧ (high.Has j ↔ 10 < x) ∧
    (evenW.Has j ↔ -2 ≤ x ∧ x ≤ 2) ∧ (oddW.Has j ↔ 18 < x ∧ x < 22)

def YResult (y : K) (j : Int) :=
  freeY.Has j ∧ (plusY.Has j ↔ y ≤ 5) ∧ (minusY.Has j ↔ 0 < y ∧ y ≤ 5)

theorem horizontal {x : K} (l : -8 ≤ x) (h : x ≤ 28) :
    ∃ i j, R32 (50331648+x) i ∧ Sum32 K i j ∧ XResult x j := by
  unfold XResult
  by_cases c0 : x ≤ -6
  · refine ⟨1279262718,(-1266679828),of_cuts (l:=50331638) (h:=50331642) (by unfold CutCert; decide +kernel)
      (by grind) (by grind),of_sum (by unfold AddCert; decide +kernel),?_⟩
    simp only [Band.Has,low,high,freeX,evenW,oddW]
    grind
  by_cases c1 : x < -2
  · refine ⟨1279262719,(-1266679826),of_cuts (l:=50331642) (h:=50331646) (by unfold CutCert; decide +kernel)
      (by grind) (by grind),of_sum (by unfold AddCert; decide +kernel),?_⟩
    simp only [Band.Has,low,high,freeX,evenW,oddW]
    grind
  by_cases c2 : x ≤ 2
  · refine ⟨1279262720,(-1266679824),of_cuts (l:=50331646) (h:=50331650) (by unfold CutCert; decide +kernel)
      (by grind) (by grind),of_sum (by unfold AddCert; decide +kernel),?_⟩
    simp only [Band.Has,low,high,freeX,evenW,oddW]
    grind
  by_cases c3 : x < 6
  · refine ⟨1279262721,(-1266679822),of_cuts (l:=50331650) (h:=50331654) (by unfold CutCert; decide +kernel)
      (by grind) (by grind),of_sum (by unfold AddCert; decide +kernel),?_⟩
    simp only [Band.Has,low,high,freeX,evenW,oddW]
    grind
  by_cases c4 : x ≤ 10
  · refine ⟨1279262722,(-1266679820),of_cuts (l:=50331654) (h:=50331658) (by unfold CutCert; decide +kernel)
      (by grind) (by grind),of_sum (by unfold AddCert; decide +kernel),?_⟩
    simp only [Band.Has,low,high,freeX,evenW,oddW]
    grind
  by_cases c5 : x < 14
  · refine ⟨1279262723,(-1266679818),of_cuts (l:=50331658) (h:=50331662) (by unfold CutCert; decide +kernel)
      (by grind) (by grind),of_sum (by unfold AddCert; decide +kernel),?_⟩
    simp only [Band.Has,low,high,freeX,evenW,oddW]
    grind
  by_cases c6 : x ≤ 18
  · refine ⟨1279262724,(-1266679816),of_cuts (l:=50331662) (h:=50331666) (by unfold CutCert; decide +kernel)
      (by grind) (by grind),of_sum (by unfold AddCert; decide +kernel),?_⟩
    simp only [Band.Has,low,high,freeX,evenW,oddW]
    grind
  by_cases c7 : x < 22
  · refine ⟨1279262725,(-1266679814),of_cuts (l:=50331666) (h:=50331670) (by unfold CutCert; decide +kernel)
      (by grind) (by grind),of_sum (by unfold AddCert; decide +kernel),?_⟩
    simp only [Band.Has,low,high,freeX,evenW,oddW]
    grind
  by_cases c8 : x ≤ 26
  · refine ⟨1279262726,(-1266679812),of_cuts (l:=50331670) (h:=50331674) (by unfold CutCert; decide +kernel)
      (by grind) (by grind),of_sum (by unfold AddCert; decide +kernel),?_⟩
    simp only [Band.Has,low,high,freeX,evenW,oddW]
    grind
  refine ⟨1279262727,(-1266679810),of_cuts (l:=50331674) (h:=50331678) (by unfold CutCert; decide +kernel)
    (by grind) (by grind),of_sum (by unfold AddCert; decide +kernel),?_⟩
  simp only [Band.Has,low,high,freeX,evenW,oddW]
  grind

def openRoof : Band := ⟨-1275068426,-1275068423⟩

theorem roof_rank : openRoof.Physical (-33554472) (-33554460) := by
  unfold Band.Physical Band.Good
  decide +kernel

theorem vertical_full {y : K} (l : 0 ≤ y) (h : y ≤ 12) :
    ∃ i j, R32 (33554429+y) i ∧ Sum32 K i j ∧ YResult y j ∧ (openRoof.Has j ↔ y < 9) := by
  unfold YResult
  by_cases c0 : y ≤ 0
  · refine ⟨1275068414,(-1275068425),of_cuts (l:=33554427) (h:=33554429) (by unfold CutCert; decide +kernel)
      (by grind) (by grind),of_sum (by unfold AddCert; decide +kernel),?_⟩
    simp only [Band.Has,freeY,plusY,minusY,openRoof]
    grind
  by_cases c1 : y < 2
  · refine ⟨1275068415,(-1275068424),of_cuts (l:=33554429) (h:=33554431) (by unfold CutCert; decide +kernel)
      (by grind) (by grind),of_sum (by unfold AddCert; decide +kernel),?_⟩
    simp only [Band.Has,freeY,plusY,minusY,openRoof]
    grind
  by_cases c2 : y ≤ 5
  · refine ⟨1275068416,(-1275068424),of_cuts (l:=33554431) (h:=33554434) (by unfold CutCert; decide +kernel)
      (by grind) (by grind),of_sum (by unfold AddCert; decide +kernel),?_⟩
    simp only [Band.Has,freeY,plusY,minusY,openRoof]
    grind
  by_cases c3 : y < 9
  · refine ⟨1275068417,(-1275068423),of_cuts (l:=33554434) (h:=33554438) (by unfold CutCert; decide +kernel)
      (by grind) (by grind),of_sum (by unfold AddCert; decide +kernel),?_⟩
    simp only [Band.Has,freeY,plusY,minusY,openRoof]
    grind
  refine ⟨1275068418,(-1275068422),of_cuts (l:=33554438) (h:=33554442) (by unfold CutCert; decide +kernel)
    (by grind) (by grind),of_sum (by unfold AddCert; decide +kernel),?_⟩
  simp only [Band.Has,freeY,plusY,minusY,openRoof]
  grind

theorem vertical {y : K} (l : 0 ≤ y) (h : y ≤ 12) :
    ∃ i j, R32 (33554429+y) i ∧ Sum32 K i j ∧ YResult y j := by
  obtain ⟨i,j,a,b,c,_⟩ := vertical_full l h
  exact ⟨i,j,a,b,c⟩

end Station
end CriticalLayers
