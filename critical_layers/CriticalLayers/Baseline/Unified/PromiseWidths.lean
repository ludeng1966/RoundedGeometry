import Unified.PromiseValid

/-!
Bit bounds for the actual fields of the output. The box and pins have
denominator 1 after the exponent shift, including the new wall. Bounds
refer to the binary magnitude prior to adding a sign.
-/
open Lean.Grind Std
namespace Unified
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
open RN Wiring Wiring.Frame Margin
namespace Rails
variable {f : Formula} {t : Nat} {e : K}

open Pillar
namespace Endpoint
attribute [local instance] Semiring.natCast Ring.intCast
variable {p q : Site} {k l x z : Int} {j : Nat} {v : Port} {b c : Bool}


def width (f : Formula) := 3*(Fmt f).p

theorem width_eq (f : Formula) : width f = 3*prec f+3 := by
  rw [width,(format_parameters f).1]; omega

theorem short_index (h : FiniteRank (Fmt f) k) : k.natAbs < 2^width f := by
  rw [FiniteRank,Fmt,shifted_limit] at h
  have m := Nat.pow_le_pow_right (n:=2) (by decide)
    (show 2*prec f+1 ≤ width f by rw [width_eq]; omega)
  have := short_ranks f; omega

theorem extreme_limit (f : Formula) :
    Rank.pos (format f) (Rank.K (format f)+1) ≤ 2^(3*prec f) := by
  rw [Rank.extreme,Rank.B,← Nat.pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have := prec_hi f
  simp only [Frame.format,baseExp]
  omega

theorem short_value (h : FiniteRank (format f) k) :
    (Rank.val (format f) k).natAbs < 2^(3*prec f) := by
  let F := format f
  let n := Rank.K F + 1
  have e := extreme_limit f
  have hi := Rank.increasing F (d:=1) (by decide) k (n:Int) (by unfold n F; unfold FiniteRank at h; omega)
  have lo := Rank.increasing F (d:=1) (by decide) (-(n:Int)) k (by unfold n F; unfold FiniteRank at h; omega)
  simp only [Rank.center,Int.natCast_one,Int.mul_one,Rank.odd] at hi lo
  have a : Rank.val F (n:Int) = (Rank.pos F n:Int) := by
    rw [Rank.val,ite_eq_right (by omega),Int.natAbs_natCast]
  rw [a] at hi lo
  change Rank.pos F n ≤ _ at e
  change (Rank.val F k).natAbs < _
  omega

theorem integral_amount (h : FiniteRank (format f) k)
    (g : unit f ∣ Rank.val (format f) k) :
    ∃ i : Int, amount f k = (i:Rat) ∧ i.natAbs+1 < 2^width f := by
  have small := short_value h
  obtain ⟨r,m⟩ := g
  have rlim : r.natAbs < 2^(3*prec f) := by
    have u : 0 < (unit f).natAbs := Int.natAbs_pos.mpr (by have := Frame.unit_pos f; omega)
    have s := Nat.mul_le_mul_right r.natAbs (show 1 ≤ (unit f).natAbs by omega)
    rw [m,Int.natAbs_mul] at small
    omega
  refine ⟨2*r,?_,?_⟩
  · have step1 : RealAxis.embed (D Rat f) (unit f) = 1 := unit_length f
    rw [amount,value_exact,unit_shift,shifted_center,RealAxis.centre,m,
      show 2*(unit f*r) = 2*r*unit f by grind,RealAxis.embed,Rat.intCast_mul (2*r)]
    unfold RealAxis.embed D at step1
    rw [Semiring.mul_assoc,step1,Semiring.mul_one]
  rw [Int.natAbs_mul,show (2:Int).natAbs = 2 by rfl,width_eq,Nat.pow_add,show (2:Nat)^3=8 by decide]
  omega

def Short (f : Formula) (q : Rat) := q.den=1 ∧ q.num.natAbs < 2^width f

theorem short_amount (h : FiniteRank (format f) k)
    (g : unit f ∣ Rank.val (format f) k) :
    Short f (amount f k) ∧ Short f (amount f k-1) := by
  obtain ⟨i,e,m⟩ := integral_amount h g
  rw [e,show (i:Rat)-1 = ((i-1:Int):Rat) by simp]
  simp only [Short,Rat.num_intCast,Rat.den_intCast,true_and]; omega

theorem short_in_range (f : Formula) (i : Fin 3) {r : Int}
    (a : first f i ≤ r) (u : r ≤ last f i) : Short f (amount f r) :=
  (short_amount (inner_rank f i a u) (granular f i r a u)).1

theorem short_pin (f : Formula) :
    Short f (amount f (anchorRank f (pinK f))) ∧
    Short f (amount f (anchorRank f (pinK f))-1) := by
  have h := (halo_start f).2
  exact short_amount (halo_finite h) (by rw [halo_val h]; exact Int.dvd_mul_left _ _)



theorem short_box (f : Formula) (i : Fin 3) :
    Short f ((instance3 f).lo i) ∧ Short f ((instance3 f).hi i) := by
  refine ⟨?_,short_in_range f i (Int.le_of_lt (strict_ranges f i)) (Int.le_refl _)⟩
  rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl
  · exact (short_pin f).2
  · exact short_in_range f 1 (Int.le_of_lt (left_inside f).1) (Int.le_of_lt (left_inside f).2)
  exact short_in_range f 2 (Int.le_refl _) (Int.le_of_lt (strict_ranges f 2))

theorem short_fixed (f : Formula) (b : Bool) (i : Fin 3) : Short f (fixed f b i) := by
  have v (j : Fin 3) : Short f (amount f (coords f (tip f b) j)) := by
    have m := probe_strict f (tip f b) (by cases b <;> simp [tip]) j
    exact short_in_range f j (by omega) (by omega)
  rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl
  · exact (short_pin f).1
  · cases b <;> exact v 1
  exact v 2

theorem unary_bounds (f : Formula) :
    (Fmt f).p + (Fmt f).lo.natAbs + (Fmt f).hi.natAbs ≤ 3*prec f+14 ∧
    width f ≤ 105*f.n+48*f.m+525 := by
  have := format_parameters f
  have := prec_hi f
  have := format_size f
  rw [width_eq]
  omega

end Endpoint
end Rails
end Unified
