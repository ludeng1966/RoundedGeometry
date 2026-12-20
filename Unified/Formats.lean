import RankParity
import RN32Proof.MixedRounding

/-!
A common rank coordinate for the two developments. The rank step in
Rank.pos is one subnormal. RN.q and RN.Mixed.q64 use half that step.
The equalities also cover the carry positions outside the finite range.
-/
open Lean.Grind Std
namespace Unified

def binary32 : Rank.Format := ⟨24, -126, 127, by decide, by decide⟩
def binary64 : Rank.Format := ⟨53, -1022, 1023, by decide, by decide⟩

theorem top32 : (Rank.K binary32 : Int) = RN.top := by decide +kernel
theorem top64 : (Rank.K binary64 : Int) = RN.Mixed.top64 := by decide +kernel

/-- Direct encoding, without iterating once for each lower rank. -/
def magnitude (F : Rank.Format) (n : Nat) : Int :=
  let b := Rank.B F
  let e := n / b
  (if e = 0 then (n : Int) else (b : Int) + (n % b : Nat)) * RN.stride e

def code (F : Rank.Format) (i : Int) :=
  if i < 0 then -magnitude F i.natAbs else magnitude F i.natAbs

theorem magnitude_eq (F : Rank.Format) (n : Nat) :
    magnitude F n = 2 * (Rank.pos F n : Int) := by
  have bp : 0 < Rank.B F := Nat.pow_pos (by decide)
  have s : (if n / Rank.B F = 0 then (n : Int) else (Rank.B F : Int) + (n % Rank.B F : Nat)) =
      (Rank.sig F (n:Int) : Int) := by
    unfold Rank.sig
    rw [Int.natAbs_natCast]
    by_cases a : n < Rank.B F
    · simp [Nat.div_eq_of_lt a,Nat.mod_eq_of_lt a,a]
    · have b := (Nat.le_div_iff_mul_le bp).mpr (show 1 * Rank.B F ≤ n by omega)
      simp [show n / Rank.B F ≠ 0 by omega,a,Int.add_comm]
  simp only [magnitude, s, RN.stride, Rank.encoding, Int.natCast_mul, Int.natCast_pow,
    show max 1 (n / Rank.B F) = n / Rank.B F - 1 + 1 by omega,
    Int.pow_succ]
  grind

theorem code_eq (F : Rank.Format) (i : Int) : code F i = 2 * Rank.val F i := by
  simp only [code,Rank.val,magnitude_eq]
  split <;> omega

theorem code32 (i : Int) : code binary32 i = RN.q i := rfl
theorem code64 (i : Int) : code binary64 i = RN.Mixed.q64 i := rfl

theorem code_strict (F : Rank.Format) {i j : Int} (h : i < j) : code F i < code F j := by
  have a := Rank.increasing F (d:=1) (by decide) i j h
  simp only [Rank.center,Int.natCast_one,Int.mul_one] at a
  rw [code_eq,code_eq]
  omega

theorem twice_wall (F : Rank.Format) (i : Int) :
    code F i + code F (i+1) = 2 * Rank.wall F 1 i := by
  rw [code_eq,code_eq]
  simp only [Rank.wall,Int.natCast_one,Int.mul_one]
  omega

theorem wall32 (i : Int) : RN.wall2 i = 2 * Rank.wall binary32 1 i := twice_wall binary32 i

end Unified
