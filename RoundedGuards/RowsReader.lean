import RowsRank
namespace Wiring.Rows
open Pillar
variable {f : Spec} {i j e : Nat} {a b k x y z m n : Int}
open Frame (pow2 pos2 pow2_add pow2_mod pow2_mono pow2_step Alpha diff closest err no_tie)

def liveK (j : Nat) : Int := 4*(j:Int)+2
def gray (j i : Nat) : Bool := decide ((j / 2^i)%4 = 0 ∨ (j / 2^i)%4 = 3)
def active (v : Nat → Bool) (t : Mark) := v t.bit != t.prime
def exp (t : Mark) := t.bit+4

theorem live (j : Nat) : Live (liveK j) := by unfold Live liveK; omega
theorem anch (h : j < N f) : Anch f (liveK j) := by unfold Anch liveK; omega

theorem gray_digit (j i : Nat) :
    gray j i = true ↔ (j/2^i)%2 = (j/2^(i+1))%2 := by
  simp only [gray,decide_eq_true_eq,Nat.pow_succ,← Nat.div_div_eq_div_mul]
  have h : j / 2^i / 2 / 2 = j / 2^i / 4 := Nat.div_div_eq_div_mul _ _ _
  omega

/-- The quarter-period boundaries are missed even for the first bit. -/
theorem gray_read (j i : Nat) :
    Alpha (pow2 (i+4)) (liveK j) ↔ gray j i = true := by
  let q := (j/2^i : Nat)
  let h := pow2 i
  let T := pow2 (i+4)
  have te : T = h*16 := pow2_add i 4
  have hp : 0 < h := pos2 _
  have tq : (q:Int) = (j:Int)/h := by
    unfold q h pow2; rw [Int.natCast_ediv,Int.natCast_pow]; rfl
  have b : (q:Int)*h ≤ j ∧ (j:Int) < (q:Int)*h+h := by
    rw [tq]
    have := Int.ediv_mul_add_emod (j:Int) h
    have := Int.emod_nonneg (j:Int) (by omega : h ≠ 0)
    have := Int.emod_lt_of_pos (j:Int) hp
    omega
  let a := (q:Int)/4
  have span : (a+1)*T = a*T+T := by rw [Int.add_mul,Int.one_mul]
  have eq : (q:Int)*h = a*(4*h)+((q:Int)%4)*h := by
    rw [← Int.mul_assoc,← Int.add_mul,Int.ediv_mul_add_emod]
  have at0 : a*T = 4*(a*(4*h)) := by rw [te]; grind
  change (∃ u : Int, mag (liveK j - u*T) < T/4) ↔ _
  simp only [gray,decide_eq_true_eq,liveK,mag]
  change _ ↔ q%4 = 0 ∨ q%4 = 3
  rcases (show (q:Int)%4=0 ∨ (q:Int)%4=1 ∨ (q:Int)%4=2 ∨ (q:Int)%4=3 by omega)
    with v|v|v|v <;> rw [v] at eq
  · exact ⟨fun _ => by omega,fun _ => ⟨a,by omega⟩⟩
  · constructor
    · rintro ⟨u,h⟩
      by_cases l : u ≤ a
      · have := Int.mul_le_mul_of_nonneg_right l (show 0 ≤ T by omega); omega
      have := Int.mul_le_mul_of_nonneg_right (show a+1 ≤ u by omega) (show 0 ≤ T by omega); omega
    omega
  · constructor
    · rintro ⟨u,h⟩
      by_cases l : u ≤ a
      · have := Int.mul_le_mul_of_nonneg_right l (show 0 ≤ T by omega); omega
      have := Int.mul_le_mul_of_nonneg_right (show a+1 ≤ u by omega) (show 0 ≤ T by omega); omega
    omega
  exact ⟨fun _ => by omega,fun _ => ⟨a+1,by omega⟩⟩

theorem div_period (h : 4 ≤ e) : 16 ∣ pow2 e ∧ 16 ≤ pow2 e :=
  ⟨pow2_mod (i:=4) (by omega),pow2_mono (i:=4) h⟩

theorem err_range {T : Int} (d : 16 ∣ T) (h : 16 ≤ T) (k : Int) (v : Bool) :
    -T ≤ 2*err k T v ∧ 2*err k T v < T := by
  have e := Int.ediv_mul_add_emod (diff k T v+T/2) T
  have m := Int.emod_nonneg (diff k T v+T/2) (show T ≠ 0 by omega)
  have n := Int.emod_lt_of_pos (diff k T v+T/2) (show 0 < T by omega)
  unfold err closest; omega

theorem closest_range {T : Int} (d : 16 ∣ T) (h : 16 ≤ T) (u : Anch f k) (v : Bool) :
    0 ≤ closest k T v ∧ closest k T v ≤ k+1 := by
  have := drift u
  have er := err_range d h k v
  have df : k-T/2 ≤ diff k T v ∧ diff k T v ≤ k := by cases v <;> simp [diff] <;> omega
  unfold err at er
  by_cases neg : closest k T v < 0
  · have p := spaced (d:=T) (by omega) neg
    rw [Int.zero_mul] at p; omega
  by_cases lt : k+1 < closest k T v
  · have p := spaced (d:=T) (by omega) lt
    have m := Int.mul_le_mul_of_nonneg_left (show 1 ≤ T by omega) (show 0 ≤ k+1 by omega)
    rw [Int.mul_one] at m; omega
  omega

theorem two_halves {T : Int} (d : 16 ∣ T) (h : 16 ≤ T) (l : Live k) (v : Bool) :
    (-T < 4*err k T v ∧ 4*err k T v < T) ↔ ¬(Alpha T k ↔ v = true) := by
  have tie := no_tie d l v
  have range := err_range d h k v
  cases v with
  | false =>
    simp only [err,diff,Bool.false_eq_true,↓reduceIte,Int.sub_zero] at range tie ⊢
    simp only [iff_false,Classical.not_not]
    refine ⟨fun g => ⟨closest k T false,by unfold mag; omega⟩,?_⟩
    rintro ⟨a,p⟩
    unfold mag at p
    rcases (show a < closest k T false ∨ a = closest k T false ∨ closest k T false < a by omega) with s|s|s
    · have := spaced (d:=T) (by omega) s; omega
    · rw [s] at p; omega
    have := spaced (d:=T) (by omega) s; omega
  | true =>
    simp only [err,diff,↓reduceIte,iff_true] at range tie ⊢
    constructor
    · rintro ok ⟨a,w⟩
      unfold mag at w
      by_cases s : a ≤ closest k T true
      · have := Int.mul_le_mul_of_nonneg_right s (show 0 ≤ T by omega); omega
      have := spaced (d:=T) (a:=closest k T true) (b:=a) (by omega) (by omega); omega
    intro out
    have g (a : Int) : ¬ mag (k-a*T) < T/4 := fun p => out ⟨a,p⟩
    have lo := g (closest k T true); have hi := g (closest k T true+1)
    rw [Int.add_mul,Int.one_mul] at hi
    unfold mag at lo hi; omega

def markM (f : Spec) (e : Nat) (v : Bool) := 2*ticks f-mult f e-(if v then 1 else 0)
def deleteM (f : Spec) (k : Int) (e : Nat) (v : Bool) :=
  ticks f + mult f e/2 + closest k (pow2 e) v
def mark (f : Spec) (t : Mark) :=
  -block f (exp t-1)-markM f (exp t) (t.prime)
def loc (f : Spec) (k : Int) (t : Mark) :=
  -block f (exp t)-deleteM f k (exp t) (t.prime)

theorem mark_bounds (f : Spec) (l : 4 ≤ e) (h : e ≤ peak f) (v : Bool) :
    7*ticks f/4 < markM f e v ∧ markM f e v < 2*ticks f := by
  have := mult_bounds f (by omega) h
  have := tick_size f
  unfold markM; split <;> omega

theorem delete_bounds (a : Anch f k) (l : 4 ≤ e) (h : e ≤ peak f) (v : Bool) :
    ticks f+2 ≤ deleteM f k e v ∧ deleteM f k e v < 5*ticks f/4 := by
  have := mult_bounds f (by omega) h
  have := tick_size f
  have := drift a
  have := closest_range (div_period l).1 (div_period l).2 a v
  unfold deleteM; omega

theorem half_step (l : 4 ≤ e) : pow2 e = 2*pow2 (e-1) := by
  simpa only [Nat.sub_add_cancel (show 1 ≤ e by omega)] using pow2_step (e-1)

theorem read_error (f : Spec) (k : Int) (l : 4 ≤ e) (h : e ≤ peak f) (v : Bool) :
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


theorem exp_small {t : Mark} (h : t.bit < f.r) :
    4 ≤ exp t ∧ exp t ≤ peak f := by unfold peak exp; omega

theorem read_cell (a : j < N f) (t : Mark) (s : t.bit < f.r) (x : Int) :
    Hit f (liveK j) x (mark f t) ↔
      active (gray j) t = true ∧ x = loc f (liveK j) t := by
  obtain ⟨lo,hi⟩ := exp_small s
  have h := half_step lo
  have u := mark_bounds f lo hi t.prime
  have v := delete_bounds (anch a) lo hi t.prime
  have := tick_size f
  obtain ⟨d,b⟩ := div_period lo
  have er := err_range d b (liveK j) t.prime
  have tie := no_tie d (live j) t.prime
  have bit : active (gray j) t = true ↔ ¬(Alpha (pow2 (exp t)) (liveK j) ↔ t.prime = true) := by
    rw [exp,gray_read]; unfold active; cases gray j t.bit <;> cases t.prime <;> decide
  rw [mark,loc,singleton (anch a) (by omega) (by omega) (by omega) (by omega)
    (read_error f (liveK j) lo hi t.prime) (by omega) (by omega),
    bit,← two_halves d b (live j)]
  omega

theorem apart (a : Anch f k) {t u : Mark} (ht : t.bit < f.r)
    (hu : u.bit < f.r) (lt : t.bit < u.bit) :
    loc f k u + 2 ≤ loc f k t := by
  have := block_mono f (i:=exp t) (j:=exp u) (by unfold exp; omega)
  have := delete_bounds a (exp_small ht).1 (exp_small ht).2 t.prime
  have := delete_bounds a (exp_small hu).1 (exp_small hu).2 u.prime
  have := tick_size f
  unfold loc; omega

end Wiring.Rows
