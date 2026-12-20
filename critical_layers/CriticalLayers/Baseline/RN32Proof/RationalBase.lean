open Lean.Grind Std
namespace RN
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
attribute [local instance] Semiring.natCast Ring.intCast

def dyadicD (x : Int) : K := (x : K) * ((2:K)^1074)⁻¹

structure RationalLineD (f : Rat → K) : Prop where
  order : ∀ x y, f x ≤ f y ↔ x ≤ y
  add : ∀ x y, f x + f y = f (x+y)
  zero : f 0 = 0
  units : ∀ x, dyadicD x = f (dyadicD x)

section Embedding
attribute [local instance] Semiring.natCast Ring.intCast

def ratLineD (value : Rat) : K := (value.num : K) / ((value.den : Int) : K)

theorem ratDenD (value : Rat) : 0 < ((value.den : Int) : K) :=
  OrderedRing.pos_intCast_of_pos _ (by have := value.den_nz; omega)

theorem ratClearD (value : Rat) : ratLineD value * ((value.den : Int) : K) = (value.num : K) := by
  have := ratDenD (K:=K) value
  exact Field.div_mul_cancel (by grind)

theorem ratFractionD (num den : Int) (nz : den ≠ 0) :
    ratLineD (Rat.divInt num den) * (den : K) = (num : K) := by
  let value := Rat.divInt num den
  have eq := (Rat.divInt_eq_divInt_iff (by have := value.den_nz; omega : (value.den : Int) ≠ 0) nz).mp
    (Rat.num_divInt_den value)
  have cast := congrArg (fun val : Int => (val : K)) eq
  simp only [Ring.intCast_mul] at cast
  have clear := ratClearD (K:=K) value
  have pos := ratDenD (K:=K) value
  change ratLineD value * (den : K) = (num : K)
  grind

theorem rationalLineD : RationalLineD (ratLineD (K:=K)) := by
  constructor
  · intro left right
    have pos := OrderedRing.mul_pos (ratDenD (K:=K) left) (ratDenD (K:=K) right)
    rw [← Field.IsOrdered.mul_le_mul_iff_of_pos_right pos,Rat.le_iff]
    have cross (num denom : Rat) : ratLineD num * (((num.den : Int) : K) * ((denom.den : Int) : K)) =
        ((num.num * (denom.den : Int) : Int) : K) := by
      rw [Ring.intCast_mul,← Semiring.mul_assoc,ratClearD]
    rw [cross,CommSemiring.mul_comm (((left.den : Int) : K)),cross]
    refine ⟨OrderedRing.le_of_intCast_le_intCast _ _,fun h => ?_⟩
    have cast := OrderedRing.nonneg_intCast_of_nonneg (R:=K) _ (Int.sub_nonneg_of_le h)
    rw [Ring.intCast_sub] at cast; grind
  · intro left right
    have leftNz : (left.den : Int) ≠ 0 := by have := left.den_nz; omega
    have rightNz : (right.den : Int) ≠ 0 := by have := right.den_nz; omega
    have sum := ratFractionD (K:=K) (left.num * right.den + right.num * left.den)
      ((left.den : Int) * right.den) (Int.mul_ne_zero leftNz rightNz)
    rw [← Rat.divInt_add_divInt _ _ leftNz rightNz,Rat.num_divInt_den,Rat.num_divInt_den,
      Ring.intCast_add,Ring.intCast_mul,Ring.intCast_mul,Ring.intCast_mul] at sum
    have pos := OrderedRing.mul_pos (ratDenD (K:=K) left) (ratDenD (K:=K) right)
    have cancel {a b c : K} (hp : 0 < c) (eq : a*c = b*c) : a = b := by grind
    apply cancel pos
    rw [sum,Semiring.right_distrib,← Semiring.mul_assoc,ratClearD,
      CommSemiring.mul_comm (((left.den : Int) : K)) (((right.den : Int) : K)),
      ← Semiring.mul_assoc,ratClearD]
  · have eq := ratClearD (K:=K) 0
    have := ratDenD (K:=K) 0
    rw [show (0 : Rat).num = 0 by rfl,Ring.intCast_zero] at eq
    grind
  · intro idx
    have pos : 0 < (2:Int)^1074 := Int.pow_pos (by decide)
    have nz := OrderedRing.pos_intCast_of_pos (R:=K) _ pos
    have eq := ratFractionD (K:=K) idx ((2:Int)^1074) (by omega)
    rw [Rat.divInt_eq_div,Rat.intCast_pow,Rat.intCast_ofNat,Field.div_eq_mul_inv,
      Ring.intCast_pow,Ring.intCast_ofNat] at eq
    rw [Ring.intCast_pow,Ring.intCast_ofNat] at nz
    unfold dyadicD
    rw [← eq,Semiring.mul_assoc,Field.mul_inv_cancel (by grind),Semiring.mul_one]
end Embedding

end RN
