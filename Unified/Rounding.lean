import Unified.Scale
import RealWords

/-!
Finite rounding with two overflow sentinels. Midpoint ownership is decided
before clipping, also at the two boundaries next to the virtual ranks.
-/
open Lean.Grind Std
namespace Unified
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
open RN Wiring
attribute [local instance] Semiring.natCast Ring.intCast
variable {F : Rank.Format} {x : Rat} {i j : Int}

def limit (F : Rank.Format) : Int := Rank.K F

theorem limit_odd (F : Rank.Format) : limit F % 2 = 1 := by
  have := Rank.outer F
  unfold limit
  omega

theorem limit_pos (F : Rank.Format) : 0 < limit F := by
  have := limit_odd F
  unfold limit at *
  omega

def projected (F : Rank.Format) : Mixed.Format :=
  ⟨limit F, code F, unitOf Rat F, unit_pos F, limit_pos F, code_strict F⟩

theorem projected32 : projected binary32 = Mixed.single := by
  unfold projected Mixed.single
  congr 1
theorem projected64 : projected binary64 = Mixed.double := by
  unfold projected Mixed.double
  congr 1

def value (F : Rank.Format) := (projected F).value
def cut (F : Rank.Format) (k : Int) := (value F k + value F (k+1)) / 2
def left (F : Rank.Format) := (projected F).first

theorem value_exact (F : Rank.Format) (k : Int) :
    value F k = RealAxis.centre (unitOf Rat F) F k := by
  simp only [value,projected,Mixed.Format.value,code_eq,RealAxis.centre,RealAxis.embed]

theorem cut_exact (F : Rank.Format) (k : Int) :
    cut F k = RealAxis.wall (unitOf Rat F) F k := by
  have v := congrArg (fun n : Int => (n:Rat)) (twice_wall F k)
  simp only [Rat.intCast_add,Rat.intCast_mul,Rat.intCast_ofNat] at v
  simp only [cut,value,projected,Mixed.Format.value,RealAxis.wall,RealAxis.embed]
  rw [← Semiring.right_distrib,v]
  grind

theorem lift_value (F : Rank.Format) (i : Int) :
    ratLineD (K:=K) (value F i) = RealAxis.centre (unitOf K F) F i := by
  rw [value_exact,RealAxis.centre,lift_step,lift_unit]
  rfl

theorem lift_cut (F : Rank.Format) (i : Int) :
    ratLineD (K:=K) (cut F i) = RealAxis.wall (unitOf K F) F i := by
  rw [cut_exact,RealAxis.wall,lift_step,lift_unit]
  rfl

theorem cut_strict (F : Rank.Format) (h : i < j) : cut F i < cut F j := by
  rw [cut_exact,cut_exact]
  exact RealAxis.skips (unit_pos F) F h

theorem left_iff (F : Rank.Format) (x : Rat) (i : Int) :
    left F x i = true ↔ x < cut F i ∨ x = cut F i ∧ i%2=0 := by
  simp only [left,Mixed.Format.first,decide_eq_true_eq,cut,value]
  grind

theorem left_mono (F : Rank.Format) (x : Rat) : ∀ i j, i ≤ j → left F x i → left F x j := by
  intro i j h ok
  by_cases e : i=j
  · exact e ▸ ok
  have := cut_strict F (i:=i) (j:=j) (by omega)
  rw [left_iff] at ok ⊢
  grind

def extended (F : Rank.Format) (x : Rat) :=
  RN.lower (left F x) (-limit F - 1) (limit F + 1)

def finite (F : Rank.Format) (i : Int) : Bool := decide (-limit F ≤ i ∧ i ≤ limit F)

def round (F : Rank.Format) (x : Rat) : Option Int :=
  let k := extended F x
  if finite F k then some k else none

theorem extended_spec (F : Rank.Format) (x : Rat) :
    -limit F-1 ≤ extended F x ∧ extended F x ≤ limit F + 1 ∧
    ∀ i, -limit F-1 ≤ i → i ≤ limit F →
      (left F x i = true ↔ extended F x ≤ i) := by
  obtain ⟨a,b,h⟩ := lower_spec (left F x) (left_mono F x) (-limit F-1) (limit F+1)
    (by have := limit_pos F; omega)
  exact ⟨a,b,fun i l u => h i l (by omega)⟩

theorem finite_iff (F : Rank.Format) (i : Int) : finite F i = true ↔ Frame.FiniteRank F i := by
  unfold finite Frame.FiniteRank limit
  rw [decide_eq_true_eq]

theorem real_cell (F : Rank.Format) (x : Rat) (i : Int) :
    RealAxis.Cell (unitOf K F) F i (ratLineD x) ↔
    ¬ left F x (i-1) = true ∧ left F x i = true := by
  simp only [RealAxis.Cell,← lift_cut,Rank.parity,rat_ltD,lift_eq,left_iff]
  have e : (i-1)%2 = 0 ↔ i%2 ≠ 0 := by omega
  grind

theorem extended_iff (h : Frame.FiniteRank F i) :
    extended F x = i ↔ RealAxis.Cell (unitOf K F) F i (ratLineD x) := by
  change -limit F ≤ i ∧ i ≤ limit F at h
  have a := (extended_spec F x).2.2 (i-1) (by omega) (by omega)
  have b := (extended_spec F x).2.2 i (by omega) (by omega)
  rw [real_cell,a,b]
  omega

theorem round_iff (F : Rank.Format) (x : Rat) (i : Int) :
    round F x = some i ↔ Frame.Rounds (unitOf K F) F (ratLineD x) i := by
  simp only [round,Frame.Rounds]
  split
  · rename_i ok
    rw [finite_iff] at ok
    rw [Option.some.injEq]
    constructor
    · rintro rfl
      exact ⟨ok,(extended_iff ok).mp rfl⟩
    exact fun a => (extended_iff a.1).mpr a.2
  · rename_i outside
    rw [finite_iff] at outside
    refine ⟨by intro h; contradiction,fun h => ?_⟩
    have eq := (extended_iff h.1).mpr h.2
    exact False.elim (outside (eq.symm ▸ h.1))

end Unified
