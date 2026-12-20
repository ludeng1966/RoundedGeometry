import Unified.Rounding

/-! Local lattice spacing for a window of consecutive ranks.
Using the actual occupied bins can give much stronger radius estimates
than the subnormal step of the ambient format. -/
open Lean.Grind Std
namespace Unified
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
open RN Wiring
attribute [local instance] Semiring.natCast Ring.intCast
variable {F : Rank.Format} {x : Rat} {i j : Int}

def Granular (F : Rank.Format) (l h u : Int) :=
  ∀ i, l ≤ i → i ≤ h → u ∣ Rank.val F i

theorem bin_multiple (F : Rank.Format) (e : Nat) (i : Int)
    (outer : Rank.B F * (e+1) ≤ i.natAbs) :
    (2:Int)^e ∣ Rank.val F i := by
  have p : 0 < Rank.B F := Nat.pow_pos (by decide)
  have h := (Nat.le_div_iff_mul_le p).mpr
    (show (e+1)*Rank.B F ≤ i.natAbs by rw [Nat.mul_comm]; exact outer)
  have m : (2:Int)^e ∣ (2:Int)^(i.natAbs / Rank.B F - 1) := by
    refine ⟨(2:Int)^(i.natAbs / Rank.B F - 1 - e),?_⟩
    rw [← Int.pow_add,show e + (i.natAbs / Rank.B F - 1 - e) =
      i.natAbs / Rank.B F - 1 by omega]
  have v : (2:Int)^e ∣ (Rank.pos F i.natAbs : Int) := by
    rw [Rank.encoding,Int.natCast_mul,Int.natCast_pow]
    exact Int.dvd_mul_of_dvd_right m
  unfold Rank.val
  split
  · exact Int.dvd_neg.mpr v
  exact v

theorem spaced {u a b : Int} (pos : 0 < u) (da : u ∣ a) (db : u ∣ b) (h : a < b) : a+u ≤ b := by
  obtain ⟨k,g⟩ := Int.dvd_sub db da
  have lo : 1 ≤ k := by
    by_cases neg : k ≤ 0
    · have := Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt pos) neg
      omega
    omega
  have := Int.mul_le_mul_of_nonneg_left lo (Int.le_of_lt pos)
  omega

theorem granular_step {l h u : Int} (g : Granular F l h u) (p : 0 < u)
    (a : l ≤ i) (b : i < h) : Rank.val F i + u ≤ Rank.val F (i+1) :=
  spaced p (g _ a (by omega)) (g _ (by omega) (by omega)) (Rank.inc F i)

theorem embed_le {δ : K} (d : 0 < δ) (h : i ≤ j) :
    RealAxis.embed δ i ≤ RealAxis.embed δ j := by
  have := (RealAxis.embed_order d j i).1
  have : ¬ j < i := by omega
  grind

theorem granular_mid {l h u : Int} {δ : K} (d : 0 < δ) (g : Granular F l h u)
    (p : 0 < u) (a : l ≤ i) (b : i < h) :
    RealAxis.centre δ F i + RealAxis.embed δ u ≤ RealAxis.wall δ F i ∧
    RealAxis.wall δ F i + RealAxis.embed δ u ≤ RealAxis.centre δ F (i+1) := by
  have := granular_step g p a b
  simp only [RealAxis.centre,RealAxis.wall,← RealAxis.embed_add,Rank.wall,Int.natCast_one,Int.mul_one]
  constructor <;> apply embed_le d <;> omega

theorem granular_width {l h u : Int} {δ : K} (d : 0 < δ) (g : Granular F l h u)
    (p : 0 < u) (ne : l < h) (a : l ≤ i) (b : i ≤ h) :
    RealAxis.lower δ F l i + RealAxis.embed δ u ≤ RealAxis.upper δ F h i := by
  have pos : 0 < RealAxis.embed δ u := OrderedRing.mul_pos
    (OrderedRing.pos_intCast_of_pos _ p) d
  unfold RealAxis.lower RealAxis.upper
  by_cases eq : i = l
  · have := (granular_mid d g p a (show i<h by omega)).1
    rw [ite_eq_left eq,ite_eq_right (by omega)]
    exact this
  have left := (granular_mid (i:=i-1) d g p (by omega) (by omega)).2
  rw [show i-1+1=i by omega] at left
  rw [ite_eq_right eq]
  by_cases e : i=h
  · rw [ite_eq_left e]; exact left
  rw [ite_eq_right e]
  have := (granular_mid d g p a (show i<h by omega)).1
  grind

theorem granular_room {l h u : Int} {δ : K} (d : 0 < δ) (g : Granular F l h u)
    (p : 0 < u) (a : l < i) (b : i < h) :
    RealAxis.lower δ F l i + RealAxis.embed δ u ≤ RealAxis.centre δ F i ∧
    RealAxis.centre δ F i + RealAxis.embed δ u ≤ RealAxis.upper δ F h i := by
  have left := (granular_mid (i:=i-1) d g p (by omega) (by omega)).2
  rw [show i-1+1=i by omega] at left
  simp only [RealAxis.lower,RealAxis.upper,ite_eq_right (show ¬ i=l by omega),
    ite_eq_right (show ¬ i=h by omega)]
  exact ⟨left,(granular_mid d g p (by omega) b).1⟩

end Unified
