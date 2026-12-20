import ParityReadout
import RankParity

namespace Wiring.Frame
open Pillar
variable {f : Formula} {i j e : Nat} {a b k x y z m n : Int}

/-- Tick arithmetic for the frame of Section 6. Signed compressed ranks
on the negative targets omit a common, even offset. -/
def pow2 (e : Nat) : Int := 2^e
def exponent (j : Nat) := 4+3*j
def U (f : Formula) := 2*shift f+8
def extra (f : Formula) := (U f + 1).toNat.log2 + 1
def prec (f : Formula) := exponent f.n + extra f + 16
def ticks (f : Formula) := pow2 (prec f)
def baseExp (f : Formula) := prec f + 10
def unit (f : Formula) := pow2 (baseExp f)
def mult (f : Formula) (e : Nat) := pow2 (prec f-e)
def block (f : Formula) (e : Nat) := (e:Int)*ticks f
def format (f : Formula) : Rank.Format :=
  ⟨prec f+1,-((baseExp f):Int),(exponent f.n:Int)+3,by unfold prec; omega,by omega⟩

theorem pos2 (e : Nat) : 0 < pow2 e := Int.pow_pos (by decide)
theorem ticks_pos (f : Formula) : 0 < ticks f := pos2 _
theorem unit_pos (f : Formula) : 0 < unit f := pos2 _

theorem pow2_add (a b : Nat) : pow2 (a+b) = pow2 a * pow2 b := Int.pow_add _ _ _
theorem pow2_step (a : Nat) : pow2 (a+1) = 2*pow2 a := by rw [pow2_add]; unfold pow2; grind

theorem pow2_mono (h : i ≤ j) : pow2 i ≤ pow2 j := by
  have := Int.mul_le_mul_of_nonneg_left (show 1 ≤ pow2 (j-i) by have := pos2 (j-i); omega)
    (show 0 ≤ pow2 i by have := pos2 i; omega)
  rw [← pow2_add,show i+(j-i) = j by omega,Int.mul_one] at this
  exact this

theorem pow2_mod (h : i ≤ j) : pow2 i ∣ pow2 j :=
  ⟨pow2 (j-i),by rw [← pow2_add,show i+(j-i)=j by omega]⟩

theorem scale_exp (i : Nat) : pow2 (exponent i) = scale i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [show exponent (i+1) = exponent i + 3 by unfold exponent; omega,
      pow2_add,ih,scale_step,show pow2 3 = 8 by rfl]
    omega

theorem scale_mono (h : i ≤ j) : scale i ≤ scale j := by
  rw [← scale_exp,← scale_exp]
  exact pow2_mono (by unfold exponent; omega)

theorem mult_eq (f : Formula) (h : e ≤ prec f) : pow2 e * mult f e = ticks f := by
  rw [mult,← pow2_add,show e + (prec f-e) = prec f by omega]; rfl

theorem prec_hi (f : Formula) : exponent f.n + 16 ≤ prec f := by unfold prec; omega

theorem tick_mod (f : Formula) : 64 ∣ ticks f := by
  exact pow2_mod (i:=6) (j:=prec f) (by unfold prec; omega)

theorem tick_size (f : Formula) : 65536*(scale f.n) ≤ ticks f ∧
    65536*(U f+1) < ticks f ∧ 1048576 ≤ ticks f := by
  have d := (scale_mod f.n).2.2
  have lo := pow2_mono (prec_hi f)
  rw [pow2_add,scale_exp,show pow2 16 = 65536 by rfl] at lo
  have n := Nat.lt_log2_self (n:=(U f + 1).toNat)
  have e : U f+1 < pow2 (extra f) := by
    have r : (((U f + 1).toNat:Int)) < ((2:Nat)^(extra f):Nat) := by unfold extra; omega
    rw [Int.natCast_pow] at r
    exact Int.lt_of_le_of_lt (by omega : U f + 1 ≤ ((U f+1).toNat:Int)) r
  have m := pow2_mono (i:=extra f+16) (j:=prec f) (by unfold prec; omega)
  rw [pow2_add,show pow2 16 = 65536 by rfl] at m
  unfold ticks; omega

theorem mult_bounds (f : Formula) (h : 4 ≤ e) (u : e ≤ exponent f.n) :
    65536 ≤ mult f e ∧ 16 * mult f e ≤ ticks f ∧ 8 ∣ mult f e := by
  have le := prec_hi f
  have x := pow2_mono (i:=16) (j:=prec f-e) (by omega)
  have z := pow2_mono (i:=4) (j:=e) h
  rw [show pow2 4 = 16 by rfl] at z
  have p := Int.mul_le_mul_of_nonneg_right z (show 0 ≤ mult f e by have := pos2 (prec f-e); exact Int.le_of_lt this)
  rw [mult_eq _ (by omega)] at p
  exact ⟨x,p,pow2_mod (i:=3) (j:=prec f-e) (by omega)⟩

theorem block_add (f : Formula) (j : Nat) :
    block f (j+1) = block f j + ticks f := by unfold block; rw [Int.natCast_succ,Int.add_mul,Int.one_mul]

theorem block_mono (f : Formula) (h : i < j) : block f i + ticks f ≤ block f j :=
  spaced (Int.le_of_lt (ticks_pos f)) (by omega)

theorem block_even (f : Formula) (e : Nat) : block f e % 2 = 0 := by
  obtain ⟨t,ht⟩ := tick_mod f
  have : block f e = 64*((e:Int)*t) := by unfold block; rw [ht]; grind
  omega

theorem drift (a : Anchor f k) :
    0 ≤ k ∧ 16384*k < ticks f ∧ 32768*scale f.n < ticks f := by
  have s := tick_size f; have := scale_mod f.n
  unfold Anchor at a; omega

theorem base_eq (f : Formula) : (Rank.B (format f) : Int) = ticks f := by
  simp only [Rank.B,format,Nat.add_sub_cancel,Int.natCast_pow,ticks,pow2]; rfl

end Wiring.Frame
