import WallTests
namespace Wiring.Frame
open Pillar
variable {f : Formula} {i j e : Nat} {a b k x y z m n : Int}

/-- Determine the complete fibre of an output by checking the candidate
input and both neighbours. The outside is excluded by monotonicity. -/
theorem singleton (u : Anchor f k) {e d : Nat} {m n r : Int}
    (l : ticks f < m) (h : m < 2*ticks f) (v : ticks f < n) (w : n < 2*ticks f)
    (err : ticks f+k-m*pow2 e+n*pow2 d = r)
    (left : 2*(r-pow2 e) < -pow2 d ∨ (2*(r-pow2 e) = -pow2 d ∧ (-block f d-n)%2 ≠ 0))
    (right : pow2 d < 2*(r+pow2 e) ∨ (pow2 d = 2*(r+pow2 e) ∧ (-block f d-n)%2 ≠ 0)) :
    Hit f k x (-block f d-n) ↔ x = -block f e-m ∧
      (-pow2 d < 2*r ∨ -pow2 d = 2*r ∧ (-block f d-n)%2 = 0) ∧
      (2*r < pow2 d ∨ 2*r = pow2 d ∧ (-block f d-n)%2 = 0) := by
  have lo : ¬ lower f (-block f d-n) (sum f k (-block f e-(m+1))) := by
    rw [sum_bin u e (by omega) (by omega),lower_bin f d (by omega) w,Int.add_mul,Int.one_mul]
    omega
  have hi : ¬ upper f (-block f d-n) (sum f k (-block f e-(m-1))) := by
    rw [sum_bin u e (by omega) (by omega),upper_bin f d v (by omega),Int.sub_mul,Int.one_mul]
    omega
  by_cases eq : x = -block f e-m
  · rw [eq,Hit,tests,sum_bin u e (by omega) (by omega),lower_bin f d (by omega) w,
      upper_bin f d v (by omega),err]
    simp only [true_and]
  refine ⟨?_,fun h => False.elim (eq h.1)⟩
  intro hit
  obtain ⟨left',right'⟩ := tests.mp hit
  by_cases xlt : x < -block f e-m
  · exact False.elim (lo (lower_mono left' (by omega)))
  exact False.elim (hi (upper_mono right' (by omega)))

def stationM (f : Formula) := 3*ticks f/2-1
def stationOut (f : Formula) (j : Nat) := -block f (exponent j) - stationM f
def colM (f : Formula) (j : Nat) (k : Int) :=
  stationM f + mult f (exponent j) + idx j k
def column (f : Formula) (k : Int) (j : Nat) := -block f (exponent j) - colM f j k

theorem station_bounds (f : Formula) :
    ticks f+2 ≤ stationM f ∧ stationM f < 2*ticks f ∧ stationM f%2 = 1 := by
  have := tick_size f; have := tick_mod f
  unfold stationM; omega

theorem index_small (a : Anchor f k) (j : Nat) : 0 ≤ idx j k ∧ idx j k ≤ k+1 := by
  have := drift a
  have h := idx_bounds j k
  have t := scale_mod j
  by_cases neg : idx j k < 0
  · have p := spaced (d:=scale j) (by omega) neg
    rw [Int.zero_mul] at p; omega
  by_cases lt : k+1 < idx j k
  · have p := spaced (d:=scale j) (by omega) lt
    have m := Int.mul_le_mul_of_nonneg_left (show 1 ≤ scale j by omega) (show 0 ≤ k+1 by omega)
    rw [Int.mul_one] at m
    omega
  omega

theorem col_bounds (a : Anchor f k) (v : j ≤ f.n) :
    3*ticks f/2 ≤ colM f j k ∧ colM f j k ≤ 13*ticks f/8 := by
  have := tick_size f; have := tick_mod f
  have := drift a
  have := index_small a j
  have := mult_bounds f (e:=exponent j) (by unfold exponent; omega) (by unfold exponent; omega)
  unfold colM stationM; omega

theorem station_cell (a : Anchor f k) (v : j ≤ f.n) (x : Int) :
    Hit f k x (stationOut f j) ↔ x = column f k j ∧ Supported j k := by
  have d := scale_mod j
  have l := idx_bounds j k
  have := col_bounds a v
  have := tick_size f
  have := station_bounds f
  have := block_even f (exponent j)
  have error : ticks f+k-colM f j k*pow2 (exponent j)+stationM f*pow2 (exponent j)
      = k-idx j k*scale j := by
    have eq := mult_eq f (e:=exponent j) (by have := prec_hi f; unfold exponent at *; omega)
    unfold colM
    rw [Int.add_mul,Int.add_mul,Int.mul_comm (mult f (exponent j)),eq,scale_exp]
    omega
  have bnd := scale_exp j
  rw [stationOut,column,singleton a (by omega) (by omega) (by omega) (by omega) error
    (by omega) (by omega)]
  unfold Supported inBlock mag; omega

theorem live_threshold (a : Anchor f k) (l : Live k) (v : j ≤ f.n) (x : Int) :
    (lower f (stationOut f j) (sum f k x) ↔ column f k j ≤ x) ∧
    (upper f (stationOut f j) (sum f k x) ↔ x ≤ column f k j) :=
  unique_threshold (fun u => (station_cell a v u).trans ⟨And.left,fun eq => ⟨eq,l.support j⟩⟩) x

theorem col_apart (a : Anchor f k) (b : Anchor f y) (lt : i < j) (v : j ≤ f.n) :
    column f y j + 2 ≤ column f k i := by
  have := col_bounds a (j:=i) (by omega)
  have := col_bounds b v
  have := tick_size f
  have := block_mono f (i:=exponent i) (j:=exponent j) (by unfold exponent; omega)
  unfold column; omega

end Wiring.Frame
