import Unified.Formats
import ScaleFrame
import RN32Proof.SampleLift

/-! The half-subnormal unit and the rational embedding commute with all
the coordinates used in a rank diagram, including a common exponent shift. -/
open Lean.Grind Std
namespace Unified
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
open RN Wiring
attribute [local instance] Semiring.natCast Ring.intCast
set_option exponentiation.threshold 2048

theorem lift_eq (x y : Rat) : ratLineD (K:=K) x = ratLineD y ↔ x=y := by
  have := rat_ltD (K:=K) x y
  have := rat_ltD (K:=K) y x
  grind

theorem lift_pos (x : Rat) : 0 < ratLineD (K:=K) x ↔ 0 < x := by
  rw [← rat_ltD (K:=K),rationalLineD.zero]

theorem lift_int (i : Int) : ratLineD (K:=K) (i : Rat) = (i : K) := by
  have t := ratClearD (K:=K) (i:Rat)
  rw [Rat.den_intCast,Rat.num_intCast,Int.natCast_one,Ring.intCast_one,Semiring.mul_one] at t
  exact t

theorem lift_mul (x y : Rat) :
    ratLineD (K:=K) (x*y) = ratLineD x * ratLineD y := by
  have nzx : (x.den : Int) ≠ 0 := by have := x.den_nz; omega
  have nzy : (y.den : Int) ≠ 0 := by have := y.den_nz; omega
  have h := ratFractionD (K:=K) (x.num*y.num) ((x.den:Int)*y.den) (Int.mul_ne_zero nzx nzy)
  rw [← Rat.divInt_mul_divInt,Rat.num_divInt_den,Rat.num_divInt_den,
    Ring.intCast_mul,Ring.intCast_mul] at h
  have p := OrderedRing.mul_pos (ratDenD (K:=K) x) (ratDenD (K:=K) y)
  have cancel {a b c : K} (hc : 0 < c) (eq : a*c=b*c) : a=b := by grind
  apply cancel p
  rw [h,← ratClearD x,← ratClearD y]
  grind

theorem lift_step (δ : Rat) (i : Int) : ratLineD (K:=K) (RealAxis.embed δ i) =
    RealAxis.embed (ratLineD δ) i := by
  unfold RealAxis.embed
  rw [lift_mul,lift_int]

/-- 2^(lo-p), keeping integer exponents exact on either side of zero. -/
def unitOf (K : Type) [Field K] (F : Rank.Format) : K :=
  let z := F.lo-(F.p:Int)
  (2:K)^z.toNat / (2:K)^(-z).toNat

theorem unit_pos (F : Rank.Format) : 0 < unitOf K F := by
  simp only [unitOf,Field.div_eq_mul_inv]
  exact OrderedRing.mul_pos (Frame.power_pos _) (Field.IsOrdered.inv_pos_iff.mpr (Frame.power_pos _))

theorem cancel_mul {u v c : K} (hc : 0 < c) (e : u*c = v*c) : u=v := by grind

theorem unit_quotient (F : Rank.Format) (a b : Nat)
    (h : F.lo - (F.p:Int) = (a:Int)-(b:Int)) :
    unitOf K F = (2:K)^a / (2:K)^b := by
  let z := F.lo-(F.p:Int)
  have sum : z.toNat+b = a+(-z).toNat := by unfold z; omega
  have eq := congrArg (fun n : Nat => (2:K)^n) sum
  rw [Semiring.pow_add,Semiring.pow_add] at eq
  apply cancel_mul (OrderedRing.mul_pos (Frame.power_pos (K:=K) (-z).toNat) (Frame.power_pos b))
  change (2:K)^z.toNat / (2:K)^(-z).toNat * _ = _
  have s := Frame.power_pos (K:=K) (-z).toNat
  have t := Frame.power_pos (K:=K) b
  rw [← Semiring.mul_assoc,Field.div_mul_cancel (by grind),eq,
    CommSemiring.mul_comm ((2:K)^(-z).toNat) ((2:K)^b),← Semiring.mul_assoc,
    Field.div_mul_cancel (by grind)]

theorem lift_pow_div (a b : Nat) :
    ratLineD (K:=K) ((2:Rat)^a / (2:Rat)^b) = (2:K)^a / (2:K)^b := by
  have pos : 0 < (2:Int)^b := Int.pow_pos (by decide)
  have eq := ratFractionD (K:=K) ((2:Int)^a) ((2:Int)^b) (by omega)
  rw [Rat.divInt_eq_div,Rat.intCast_pow,Rat.intCast_pow,Rat.intCast_ofNat,
    Ring.intCast_pow,Ring.intCast_pow,Ring.intCast_ofNat] at eq
  have nz := Frame.power_pos (K:=K) b
  have sol := Field.div_mul_cancel (x:=(2:K)^a) (y:=(2:K)^b) (by grind)
  grind

theorem lift_unit (F : Rank.Format) : ratLineD (K:=K) (unitOf Rat F) = unitOf K F := by
  simp only [unitOf,lift_pow_div]

theorem unit_shift (f : Formula) (t : Nat) : unitOf K (Frame.shifted f t) = Frame.delta K f t :=
  unit_quotient _ t _ (Frame.exponent_units f t).1

theorem unit32 : unitOf Rat binary32 = RN.Mixed.single.unit := by decide +kernel
theorem unit64 : unitOf Rat binary64 = RN.Mixed.double.unit := by decide +kernel

end Unified
