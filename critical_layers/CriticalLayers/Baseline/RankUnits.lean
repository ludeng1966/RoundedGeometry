import Precision

namespace Wiring.Frame
open Pillar
variable {f : Formula} {i j e : Nat} {a b k x y z m n : Int}

def rank (f : Formula) (x : Int) := x - block f (baseExp f)
def magnitude (f : Formula) (e : Nat) (m : Int) := block f e + m
def val (f : Formula) (x : Int) := Rank.val (format f) (rank f x)
def anchorRank (f : Formula) (k : Int) := block f (baseExp f)+ticks f+k

theorem rank_parity (f : Formula) (x : Int) : rank f x % 2 = x%2 := by
  have := block_even f (baseExp f)
  unfold rank; omega

theorem raw_bin (f : Formula) (j : Nat) (v : ticks f ≤ m) (u : m ≤ 2*ticks f) :
    Rank.val (format f) (block f j + m) = m * pow2 j := by
  let F := format f
  let i := (m-ticks f).toNat
  have eq : (i:Int) = m-ticks f := by unfold i; omega
  have b : (Rank.B F : Int) = ticks f := base_eq f
  have ib : i ≤ Rank.B F := by omega
  have t := Rank.linear F (j+1) i ib
  rw [Rank.base,Nat.add_sub_cancel,← Nat.add_mul] at t
  have cast : ((Rank.pos F (Rank.B F*(j+1)+i)):Int) = m * pow2 j := by
    rw [t,Int.natCast_mul,Int.natCast_add,b,eq,Int.natCast_pow,show ticks f+(m-ticks f)=m by omega]
    rfl
  have z : block f j + m = ((Rank.B F * (j+1)+i : Nat) : Int) := by
    rw [Int.natCast_add,Int.natCast_mul,Int.natCast_succ,b,eq]
    unfold block; grind
  rw [z]
  change Rank.val F _ = _
  rw [Rank.val,ite_eq_right (by omega),Int.natAbs_natCast]
  exact cast

theorem val_bin (f : Formula) (e : Nat) (v : ticks f ≤ m) (u : m ≤ 2*ticks f) :
    val f (-block f e-m) = -(m*pow2 e)*unit f := by
  have eq : rank f (-block f e-m) = -(block f (e+baseExp f) + m) := by
    unfold rank block
    rw [Int.natCast_add,Int.add_mul]; omega
  rw [val,eq,Rank.odd,raw_bin f _ v u,pow2_add,Int.neg_mul,Int.mul_assoc]
  rfl

theorem val_anchor (a : Anchor f k) :
    Rank.val (format f) (anchorRank f k) = (ticks f + k)*unit f := by
  have := drift a
  rw [anchorRank,Int.add_assoc,raw_bin f _ (by omega) (by omega)]
  rfl

theorem inc_val (f : Formula) (lt : x < y) : val f x < val f y := by
  have h := Rank.increasing (format f) (d:=1) (by decide) (rank f x) (rank f y)
    (by unfold rank; omega)
  simpa only [Rank.center,Int.ofNat_one,Int.mul_one,val] using h

theorem le_val (f : Formula) (le : x ≤ y) : val f x ≤ val f y := by
  by_cases eq : x = y
  · rw [eq]; omega
  have := inc_val f (x:=x) (y:=y) (by omega); omega

theorem last_rank (f : Formula) :
    (Rank.K (format f):Int) = block f (baseExp f) + block f (exponent f.n) + 5*ticks f - 1 := by
  have h : (format f).hi-(format f).lo = (baseExp f:Int)+(exponent f.n:Int)+3 := by
    simp only [format]; omega
  have n := ticks_pos f
  have m : 0 < Rank.B (format f) := by have := base_eq f; omega
  have k : 0 < Rank.B (format f) * (((format f).hi-(format f).lo).toNat+2) :=
    Nat.mul_pos m (by omega)
  rw [Rank.K,Int.natCast_sub (by omega),Int.natCast_mul,base_eq,h,Int.natCast_add,
    Int.toNat_of_nonneg (by omega)]
  unfold block; grind

theorem rank_bounds (f : Formula) (h : e ≤ exponent f.n + 1)
    (l : ticks f ≤ m) (u : m ≤ 2*ticks f) :
    -(Rank.K (format f):Int) < rank f (-block f e-m) ∧ rank f (-block f e-m) < 0 := by
  have step := block_mono f (i:=e) (j:=exponent f.n+2) (by omega)
  rw [block_add,block_add] at step
  have nonneg (i : Nat) : 0 ≤ block f i := Int.mul_nonneg (by omega) (Int.le_of_lt (ticks_pos f))
  have := nonneg (baseExp f); have := nonneg e; have := tick_size f
  rw [last_rank]; unfold rank; omega

theorem anchor_bounds (a : Anchor f k) :
    0 < anchorRank f k ∧ anchorRank f k < (Rank.K (format f):Int) := by
  have nonneg (i : Nat) : 0 ≤ block f i := Int.mul_nonneg (by omega) (Int.le_of_lt (ticks_pos f))
  have := nonneg (baseExp f); have := nonneg (exponent f.n)
  have := drift a; have := tick_size f
  rw [last_rank]; unfold anchorRank; omega

end Wiring.Frame
