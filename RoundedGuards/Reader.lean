import PhaseRead
namespace Wiring.Frame
open Pillar
variable {f : Formula} {i j e : Nat} {a b k x y z m n : Int}

def markM (f : Formula) (e : Nat) (v : Bool) := 2*ticks f-mult f e-(if v then 1 else 0)
def deleteM (f : Formula) (k : Int) (e : Nat) (v : Bool) :=
  ticks f + mult f e/2 + closest k (pow2 e) v
def mark (f : Formula) (t : Test) :=
  -block f (periodExp t-1)-markM f (periodExp t) (sense t)
def loc (f : Formula) (k : Int) (t : Test) :=
  -block f (periodExp t)-deleteM f k (periodExp t) (sense t)

theorem mark_bounds (f : Formula) (l : 5 ≤ e) (h : e ≤ exponent f.n) (v : Bool) :
    7*ticks f/4 < markM f e v ∧ markM f e v < 2*ticks f := by
  have := mult_bounds f (by omega) h
  have := tick_size f
  unfold markM; split <;> omega

theorem delete_bounds (a : Anchor f k) (l : 5 ≤ e) (h : e ≤ exponent f.n) (v : Bool) :
    ticks f+2 ≤ deleteM f k e v ∧ deleteM f k e v < 5*ticks f/4 := by
  have := mult_bounds f (by omega) h
  have := tick_size f
  have := drift a
  have := closest_range (div_period l).1 (div_period l).2 a v
  unfold deleteM; omega

theorem half_step (l : 5 ≤ e) : pow2 e = 2*pow2 (e-1) := by
  simpa only [Nat.sub_add_cancel (show 1 ≤ e by omega)] using pow2_step (e-1)

theorem read_error (f : Formula) (k : Int) (l : 5 ≤ e) (h : e ≤ exponent f.n) (v : Bool) :
    ticks f+k-deleteM f k e v*pow2 e+markM f e v*pow2 (e-1) = err k (pow2 e) v := by
  have step := half_step l
  have eq := mult_eq f (e:=e) (by have := prec_hi f; omega)
  have d := mult_bounds f (by omega) h
  have ev : 2*(mult f e/2) = mult f e := by omega
  have hv : pow2 e/2 = pow2 (e-1) := by omega
  have mk : mult f e/2*pow2 e = mult f e * pow2 (e-1) := by
    rw [step,← Int.mul_assoc,Int.mul_comm (mult f e/2),ev]
  have m2 : 2*(mult f e * pow2 (e-1)) = ticks f := by rw [← eq,step]; grind
  unfold deleteM markM err diff
  rw [Int.add_mul,Int.add_mul,mk,Int.sub_mul,Int.sub_mul]
  have mx : 2*ticks f*pow2 (e-1) = ticks f*pow2 e := by rw [step]; grind
  rw [mx]
  cases v <;> simp only [Bool.false_eq_true,↓reduceIte,Int.zero_mul,Int.one_mul] at * <;> omega

theorem read_cell (a : Anchor f k) (l : Live k) (t : Test)
    (lo : 5 ≤ periodExp t) (hi : periodExp t ≤ exponent f.n) (x : Int) :
    Hit f k x (mark f t) ↔ ¬ Pass k t ∧ x = loc f k t := by
  have h := half_step lo
  have u := mark_bounds f lo hi (sense t)
  have v := delete_bounds a lo hi (sense t)
  have := tick_size f
  obtain ⟨d,b⟩ := div_period lo
  have er := err_range d b k (sense t)
  have tie := no_tie d l (sense t)
  rw [mark,loc,singleton a (by omega) (by omega) (by omega) (by omega)
    (read_error f k lo hi (sense t)) (by omega) (by omega),
    alpha_pass l,← two_halves d b l]
  omega

def Level : Test → Nat
  | .variableBit i _ | .filterBit i _ => i

theorem exp_range (t : Test) :
    exponent (Level t) < periodExp t ∧ periodExp t ≤ exponent (Level t+1) := by
  cases t <;> simp only [Level,periodExp,exponent] <;> omega

theorem exp_small (h : Level t' < f.n) :
    5 ≤ periodExp t' ∧ periodExp t' ≤ exponent f.n := by
  have := exp_range t'
  unfold exponent at *; omega

theorem inside_test (a : Anchor f k) (t : Test) (v : Level t < f.n) :
    column f k (Level t+1) < loc f k t ∧ loc f k t < column f k (Level t) := by
  have h := exp_range t
  have := col_bounds a (j:=Level t) (by omega)
  have := col_bounds a (j:=Level t+1) (by omega)
  have := tick_size f
  have := delete_bounds a (exp_small v).1 (exp_small v).2 (sense t)
  have := block_mono f h.1
  have p : block f (periodExp t) ≤ block f (exponent (Level t+1)) :=
    Int.mul_le_mul_of_nonneg_right (by omega : (periodExp t:Int) ≤ (exponent (Level t+1):Int))
      (Int.le_of_lt (ticks_pos f))
  unfold loc column; omega

end Wiring.Frame
