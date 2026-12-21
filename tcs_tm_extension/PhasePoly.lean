import PhaseFees

/-! Every formula below is checked against the original cost function
by definitional equality. Degree bounds follow by addition and
multiplication of polynomials with natural coefficients. -/
open Unified
namespace Wiring.Phase.Guards.Front.Cost
open Unified.Rails.Endpoint Unified.Rails.Endpoint.Upper
open Wiring.Phase.Slices
variable {I : Instance} {s : Bits.Stream} {n : Nat} {σ : Bool} {F : Rank.Format}
open Counting Counting.Fees

theorem slot_poly : Poly slot ∧ Growth slot 4 := (costSlot .arg).certified

theorem front_poly : Poly frontFee ∧ Growth frontFee 7 := (costFrontFee .arg).certified

theorem node_poly : Poly nodeFee ∧ Growth nodeFee 6 := (costNodeFee .arg).certified

theorem polynomial_bound : Poly polynomial ∧ Growth polynomial 11 :=
  (costPolynomial .arg).certified

theorem failure_poly : Poly (fun n => startMax n*slot n) ∧
    Growth (fun n => startMax n*slot n) 7 := malformed.certified

theorem fixed_poly (d : Nat) :
    Poly (fun n => bitMax n (fixedMax n d)) ∧
    Growth (fun n => bitMax n (fixedMax n d)) 13 := (fixedTime d).certified

theorem degree_bound (h : readBits3 s = some I) (ok : I.Legal) (σ : Bool) :
    bitCharge σ s ≤ volume I * (polynomial 1 * (s.length+1)^11) :=
  Nat.le_trans (volume_charge h ok σ) (Nat.mul_le_mul_left _ (polynomial_bound.2 _))

theorem bounded_depth {d : Nat} (h : readBits3 s = some I) (ok : I.Legal) (a : depth I ≤ d)
    (σ : Bool) : bitCharge σ s ≤ bitMax 1 (fixedMax 1 d)*(s.length+1)^13 :=
  Nat.le_trans (fixed_charge h ok σ a) ((fixed_poly d).2 _)

end Wiring.Phase.Guards.Front.Cost
