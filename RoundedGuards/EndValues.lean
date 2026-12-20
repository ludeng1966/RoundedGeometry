import Reader
namespace Wiring.Frame
open Pillar
variable {f : Formula} {i j e : Nat} {a b k x y z m n : Int}

/-- Coordinates of the input box and of the three output end intervals,
still expressed in the same common compressed rank system. -/
def farL (f : Formula) := -block f (exponent f.n)-2*ticks f
def farEnd (f : Formula) := -block f (exponent f.n)-7*ticks f/4
def nearEnd (f : Formula) := -block f 4-5*ticks f/4
def retBegin (f : Formula) := -block f 3-ticks f
def retEnd (f : Formula) := -block f 2-7*ticks f/4
def xHi (f : Formula) := -block f 2-3*ticks f/2

def farRight (f : Formula) (k x : Int) := upper f (farEnd f) (sum f k x)
def nearRight (f : Formula) (k x : Int) := upper f (nearEnd f) (sum f k x)
def backLeft (f : Formula) (k x : Int) := lower f (retBegin f) (sum f k x)
def backRight (f : Formula) (k x : Int) := upper f (retEnd f) (sum f k x)

theorem left_end (a : Anchor f k) (lo : farL f ≤ x) : lower f (farL f) (sum f k x) := by
  apply lower_mono _ lo
  have := tick_size f
  rw [farL,sum_bin a _ (by omega) (by omega),
    show -block f (exponent f.n)-2*ticks f = -block f (exponent f.n+1)-ticks f by
      rw [block_add]; omega,lower_bin f _ (by omega) (by omega),pow2_step,
    show 2*ticks f*pow2 (exponent f.n) = ticks f*(2*pow2 (exponent f.n)) by grind]
  have := pos2 (exponent f.n)
  have := drift a
  omega

theorem far_ends (a : Anchor f k) :
    farRight f k (farL f) ∧ ¬ farRight f k (farEnd f) := by
  have := tick_size f; have := tick_mod f
  have := drift a
  have := scale_mod f.n
  constructor
  · rw [farRight,farL,farEnd,sum_bin a _ (by omega) (by omega),
      upper_bin f _ (by omega) (by omega),scale_exp]
    have step := Int.mul_le_mul_of_nonneg_left
      (show (16:Int) ≤ scale f.n by omega) (show 0 ≤ 2*ticks f-7*ticks f/4 by omega)
    simp only [Int.sub_mul] at step; omega
  rw [farRight,farEnd,sum_bin a _ (by omega) (by omega),upper_bin f _ (by omega) (by omega),scale_exp]
  omega

def beforeNear (f : Formula) := -block f 4-3*ticks f/2
def beforeReturn (f : Formula) := -block f 3-5*ticks f/4
def midReturn (f : Formula) := -block f 3-17*ticks f/16

theorem near_ends (a : Anchor f k) :
    nearRight f k (beforeNear f) ∧ ¬ nearRight f k (nearEnd f) := by
  have := tick_size f; have := tick_mod f; have := drift a
  constructor
  · rw [nearRight,beforeNear,nearEnd,sum_bin a _ (by omega) (by omega),
      upper_bin f _ (by omega) (by omega),show pow2 4=16 by rfl]; omega
  rw [nearRight,nearEnd,sum_bin a _ (by omega) (by omega),
    upper_bin f _ (by omega) (by omega),show pow2 4=16 by rfl]; omega

theorem return_ends (a : Anchor f k) :
    ¬ backLeft f k (beforeReturn f) ∧ backLeft f k (midReturn f) ∧
    backRight f k (midReturn f) ∧ ¬ backRight f k (retEnd f) := by
  have := tick_size f; have := tick_mod f; have := drift a
  refine ⟨?_,?_,?_,?_⟩
  · rw [backLeft,beforeReturn,retBegin,sum_bin a _ (by omega) (by omega),
      lower_bin f _ (by omega) (by omega),show pow2 3=8 by rfl]; omega
  · rw [backLeft,midReturn,retBegin,sum_bin a _ (by omega) (by omega),
      lower_bin f _ (by omega) (by omega),show pow2 3=8 by rfl]; omega
  · rw [backRight,midReturn,retEnd,sum_bin a _ (by omega) (by omega),
      upper_bin f _ (by omega) (by omega),show pow2 3=8 by rfl,show pow2 2=4 by rfl]; omega
  rw [backRight,retEnd,sum_bin a _ (by omega) (by omega),
    upper_bin f _ (by omega) (by omega),show pow2 2=4 by rfl]; omega

theorem right_limits (f : Formula) :
    nearEnd f + 2 < beforeReturn f ∧ retEnd f < xHi f := by
  have := tick_size f
  have s : block f 4 = block f 3 + ticks f := block_add f 3
  unfold nearEnd beforeReturn retEnd xHi; omega

end Wiring.Frame
