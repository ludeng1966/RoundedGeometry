import RN32Proof.RN32Dyadic

namespace RN.Mixed

/-- Positive raw magnitudes for binary64, in units of 2^(-1075).
Mirrors RN.mag for binary32. The first normal bin shares the subnormal step. -/
def exponent64 (n : Nat) := n / 4503599627370496
def significand64 (n : Nat) : Int :=
  if exponent64 n = 0 then n else 4503599627370496 + (n % 4503599627370496 : Nat)
def magnitude64 (n : Nat) := significand64 n * stride (exponent64 n)
def q64 (i : Int) := if i < 0 then -magnitude64 i.natAbs else magnitude64 i.natAbs
def top64 : Int := 9218868437227405311

theorem magnitude_step64 (n : Nat) :
    magnitude64 (n+1) = magnitude64 n + stride (exponent64 n) := by
  unfold magnitude64
  by_cases h : exponent64 (n+1) = exponent64 n
  · rw [h,← plusOne]
    congr 1
    unfold significand64 exponent64 at *
    split <;> split <;> omega
  have e : exponent64 (n+1) = exponent64 n + 1 := by unfold exponent64 at *; omega
  have a : significand64 (n+1) = 4503599627370496 := by
    unfold significand64 exponent64 at *; split <;> omega
  rw [a,e,← plusOne]
  by_cases z : exponent64 n = 0
  · have b : significand64 n = 4503599627370495 := by
      unfold significand64 exponent64 at *; split <;> omega
    rw [z,b]; rfl
  have b : significand64 n = 9007199254740991 := by
    unfold significand64 exponent64 at *; split <;> omega
  unfold stride
  rw [b,Nat.max_eq_right (by omega),Nat.max_eq_right (by omega),Int.pow_succ]
  grind

theorem step64 (i : Int) : q64 (i+1) = q64 i +
    stride (exponent64 (if i < 0 then (i+1).natAbs else i.natAbs)) := by
  unfold q64
  by_cases h : i < 0
  · rw [ite_eq_left h,ite_eq_left h,show i.natAbs = (i+1).natAbs + 1 by omega,magnitude_step64]
    split
    · omega
    · have a : magnitude64 (i+1).natAbs = 0 := by rw [show (i+1).natAbs = 0 by omega]; rfl
      omega
  rw [ite_eq_right h,ite_eq_right h,ite_eq_right (by omega),
    show (i+1).natAbs = i.natAbs + 1 by omega,magnitude_step64]

theorem strict64 {a b : Int} (h : a < b) : q64 a < q64 b := by
  have inc (k : Int) : q64 k < q64 (k+1) := by
    rw [step64]
    exact Int.lt_add_of_pos_right _ (Int.pow_pos (by decide))
  suffices ∀ n : Nat, q64 a < q64 (a + n + 1) by
    simpa only [show a + ((b-a-1).toNat : Int) + 1 = b by omega] using this (b-a-1).toNat
  intro n
  induction n with
  | zero => simpa using inc a
  | succ n ih =>
    rw [Int.natCast_succ,← Int.add_assoc]
    exact Int.lt_trans ih (inc _)

end RN.Mixed
