import Unified.Program
import Unified.IEEEBridge

/-! Signed output ranks and exact input cell certificates. Each
certificate verifies *both* adjacent cuts and the rounded sum. -/
open Lean.Grind Std RN Unified
namespace CriticalLayers
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
variable {d : Nat}
open Wiring
namespace Station
attribute [local instance] Semiring.natCast Ring.intCast
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

abbrev R32 (x : K) (i : Int) := Frame.Rounds (unitOf K binary32) binary32 x i
abbrev centre32 (K : Type) [Field K] (i : Int) :=
  RealAxis.centre (unitOf K binary32) binary32 i
abbrev anchorRank : Int := -1283457028
abbrev Sum32 (K : Type) [LE K] [LT K] [Field K] (i j : Int) :=
  R32 (centre32 K anchorRank + centre32 K i) j

structure Band where
  lo : Int
  hi : Int
  deriving DecidableEq, Repr

def Band.Has (I : Band) (j : Int) := I.lo ≤ j ∧ j ≤ I.hi
def Band.Good (I : Band) := finite binary32 I.lo = true ∧ finite binary32 I.hi = true ∧ I.lo ≤ I.hi
def Band.Physical (I : Band) (l h : Rat) :=
  I.Good ∧ value binary32 I.lo = l ∧ value binary32 I.hi = h

def low : Band := ⟨-1266679832,-1266679822⟩
def high : Band := ⟨-1266679818,-1266679808⟩
def freeX : Band := ⟨-1266679832,-1266679808⟩
def freeY : Band := ⟨-1275068426,-1275068420⟩
def plusY : Band := ⟨-1275068425,-1275068424⟩
def minusY : Band := ⟨-1275068424,-1275068424⟩
def evenW : Band := ⟨-1266679824,-1266679824⟩
def oddW : Band := ⟨-1266679814,-1266679814⟩

theorem physical_guards :
    low.Physical (-16777264) (-16777244) ∧ high.Physical (-16777236) (-16777216) ∧
    freeX.Physical (-16777264) (-16777216) ∧ freeY.Physical (-33554472) (-33554448) ∧
    plusY.Physical (-33554468) (-33554464) ∧ minusY.Physical (-33554464) (-33554464) ∧
    evenW.Physical (-16777248) (-16777248) ∧ oddW.Physical (-16777228) (-16777228) := by
  unfold Band.Physical Band.Good
  decide +kernel

def CutCert (i l h : Int) := finite binary32 i = true ∧
  cut binary32 (i-1) = (l:Rat) ∧ cut binary32 i = (h:Rat)

def AddCert (i j : Int) :=
  let q := value binary32 anchorRank + value binary32 i
  finite binary32 j = true ∧ ¬ left binary32 q (j-1) = true ∧ left binary32 q j = true

theorem of_cuts {i l h : Int} {x : K} (c : CutCert i l h)
    (a : (l:K) < x ∨ (l:K) = x ∧ i%2 = 0)
    (b : x < (h:K) ∨ x = (h:K) ∧ i%2 = 0) : R32 x i := by
  obtain ⟨f,v,w⟩ := c
  refine ⟨(finite_iff ..).mp f,?_⟩
  simp only [RealAxis.Cell,← lift_cut,v,w,lift_int,Rank.parity]
  exact ⟨a,b⟩

theorem of_sum {i j : Int} (c : AddCert i j) : Sum32 K i j := by
  obtain ⟨f,a,b⟩ := c
  unfold Sum32 R32 centre32
  rw [← lift_value,← lift_value,rationalLineD.add]
  exact ⟨(finite_iff ..).mp f,(real_cell ..).mpr ⟨a,b⟩⟩

theorem round_unique {x : K} {i j : Int} (a : R32 x i) (b : R32 x j) : i = j :=
  RealAxis.unique (unit_pos _) a.2 b.2

theorem anchor_value : value binary32 anchorRank = -67108896 := by decide +kernel

theorem anchor_rounds {α : K} (l : -3 ≤ α) (h : α ≤ 3) : R32 (-67108896 + α) anchorRank := by
  apply of_cuts (l:= -67108900) (h:= -67108892)
  · unfold CutCert; decide +kernel
  all_goals simp only [Ring.intCast_neg]; grind

theorem y_low_tie :
    value binary32 1275068415 = 33554430 ∧
    value binary32 anchorRank + value binary32 1275068415 = -33554466 ∧
    value binary32 (-1275068424) = -33554464 ∧ AddCert 1275068415 (-1275068424) := by
  unfold AddCert
  decide +kernel

end Station
end CriticalLayers
