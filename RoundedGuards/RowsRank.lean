import PhysicalReduction

/-! The frame in §§4–5 has consecutive powers of two and includes period
16. Here the high exponent is r+5 and the low exponent is -f. Reuse the
rank arithmetic of §6 with these different endpoints and drift bounds. -/
namespace Wiring.Rows
open Pillar
open Frame (pow2 pos2 pow2_add pow2_step pow2_mono pow2_mod)

/-- A primed deletion removes G', so a positive serial literal passes
exactly when the corresponding Gray bit is true. -/
structure Mark where
  bit : Nat
  prime : Bool
  deriving Repr, DecidableEq

/-- One block of d parallel rows for §4, m blocks of three for §5.
The two precision inequalities also allow some tighter frames. -/
structure Spec where
  r : Nat
  prec : Nat
  m : Nat
  d : Nat
  b : Nat
  cuts : Nat → Nat → List Mark
  vars : 1 ≤ r
  blocks : 1 ≤ m
  lanes : 1 ≤ d
  terms : b ≤ 2
  large : r + 8 ≤ prec
  tall : 128 * (2*d*m) ≤ 2^prec
  scope : ∀ c, c < m → ∀ i, i < d → ∀ t ∈ cuts c i, t.bit < r
  unique : ∀ c, c < m → ∀ i, i < d → (cuts c i).Nodup

def N (f : Spec) := 2^f.r
def J (f : Spec) : Int := 2*(f.d:Int)*f.m-2
def peak (f : Spec) := f.r+3
def ticks (f : Spec) := pow2 f.prec
def unit (f : Spec) := pow2 f.prec
def mult (f : Spec) (e : Nat) := pow2 (f.prec-e)
def block (f : Spec) (e : Nat) := (e:Int)*ticks f
def format (f : Spec) : Rank.Format :=
  ⟨f.prec+1,-(f.prec:Int),(peak f:Int)+2,by have := f.large; omega,by omega⟩
def Anch (f : Spec) (k : Int) := 0 ≤ k ∧ k < 4*(N f:Int)
variable {f : Spec} {i j e : Nat} {a b k x y z m n : Int}

theorem N_eq (f : Spec) : (N f:Int) = pow2 f.r := by
  simp only [N,Int.natCast_pow,pow2]; rfl
theorem N_pos (f : Spec) : 0 < N f := Nat.pow_pos (by decide)
theorem top_size (f : Spec) : 0 ≤ J f ∧ 128*(J f+2) ≤ ticks f := by
  have h := f.tall
  have q : ((128 * (2*f.d*f.m) : Nat):Int) ≤ ((2^f.prec:Nat):Int) := by omega
  simp only [Int.natCast_mul,Int.natCast_pow,show ((128:Nat):Int) = 128 by rfl,show ((2:Nat):Int) = 2 by rfl] at q
  unfold J ticks pow2
  have := f.lanes
  have := Int.mul_le_mul_of_nonneg_left (show (1:Int) ≤ f.m by have := f.blocks; omega)
    (show 0 ≤ 2*(f.d:Int) by omega)
  rw [Int.mul_one] at this
  omega

theorem ticks_pos (f : Spec) : 0 < ticks f := pos2 _
theorem unit_pos (f : Spec) : 0 < unit f := pos2 _
theorem prec_hi (f : Spec) : peak f + 5 ≤ f.prec := f.large
theorem tick_mod (f : Spec) : 64 ∣ ticks f :=
  pow2_mod (i:=6) (j:=f.prec) (by have := f.large; omega)
theorem tick_size (f : Spec) : 256*(N f:Int) ≤ ticks f ∧ 512 ≤ ticks f := by
  have h := pow2_mono f.large
  rw [pow2_add,show pow2 8 = 256 by rfl,← N_eq] at h
  have b := pow2_mono (i:=9) (j:=f.prec) (by have := f.large; have := f.vars; omega)
  exact ⟨by unfold ticks; omega,b⟩
theorem drift (a : Anch f k) : 0 ≤ k ∧ 64*k < ticks f := by
  have := tick_size f; unfold Anch at a; omega

theorem mult_eq (f : Spec) (h : e ≤ f.prec) : pow2 e * mult f e = ticks f := by
  rw [mult,← pow2_add,show e + (f.prec-e) = f.prec by omega]; rfl

theorem mult_bounds (f : Spec) (h : 4 ≤ e) (u : e ≤ peak f) :
    32 ≤ mult f e ∧ 16 * mult f e ≤ ticks f ∧ 8 ∣ mult f e := by
  have le := prec_hi f
  have x := pow2_mono (i:=5) (j:=f.prec-e) (by omega)
  have z := pow2_mono (i:=4) (j:=e) h
  rw [show pow2 4 = 16 by rfl] at z
  have p := Int.mul_le_mul_of_nonneg_right z (show 0 ≤ mult f e by have := pos2 (f.prec-e); exact Int.le_of_lt this)
  rw [mult_eq _ (by omega)] at p
  exact ⟨x,p,pow2_mod (i:=3) (j:=f.prec-e) (by omega)⟩

theorem block_add (f : Spec) (j : Nat) :
    block f (j+1) = block f j + ticks f := by unfold block; rw [Int.natCast_succ,Int.add_mul,Int.one_mul]

theorem block_mono (f : Spec) (h : i < j) : block f i + ticks f ≤ block f j :=
  spaced (Int.le_of_lt (ticks_pos f)) (by omega)

theorem block_even (f : Spec) (e : Nat) : block f e % 2 = 0 := by
  obtain ⟨t,ht⟩ := tick_mod f
  have : block f e = 64*((e:Int)*t) := by unfold block; rw [ht]; grind
  omega

theorem base_eq (f : Spec) : (Rank.B (format f) : Int) = ticks f := by
  simp only [Rank.B,format,Nat.add_sub_cancel,Int.natCast_pow,ticks,pow2]; rfl

def rank (f : Spec) (x : Int) := x - block f (f.prec)
def magnitude (f : Spec) (e : Nat) (m : Int) := block f e + m
def val (f : Spec) (x : Int) := Rank.val (format f) (rank f x)
def anchorRank (f : Spec) (k : Int) := block f (f.prec)+ticks f+k

theorem rank_parity (f : Spec) (x : Int) : rank f x % 2 = x%2 := by
  have := block_even f (f.prec)
  unfold rank; omega

theorem raw_bin (f : Spec) (j : Nat) (v : ticks f ≤ m) (u : m ≤ 2*ticks f) :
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

theorem val_bin (f : Spec) (e : Nat) (v : ticks f ≤ m) (u : m ≤ 2*ticks f) :
    val f (-block f e-m) = -(m*pow2 e)*unit f := by
  have eq : rank f (-block f e-m) = -(block f (e+f.prec) + m) := by
    unfold rank block
    rw [Int.natCast_add,Int.add_mul]; omega
  rw [val,eq,Rank.odd,raw_bin f _ v u,pow2_add,Int.neg_mul,Int.mul_assoc]
  rfl

theorem val_anchor (a : Anch f k) :
    Rank.val (format f) (anchorRank f k) = (ticks f + k)*unit f := by
  have := drift a
  rw [anchorRank,Int.add_assoc,raw_bin f _ (by omega) (by omega)]
  rfl

theorem inc_val (f : Spec) (lt : x < y) : val f x < val f y := by
  have h := Rank.increasing (format f) (d:=1) (by decide) (rank f x) (rank f y)
    (by unfold rank; omega)
  simpa only [Rank.center,Int.ofNat_one,Int.mul_one,val] using h

theorem le_val (f : Spec) (le : x ≤ y) : val f x ≤ val f y := by
  by_cases eq : x = y
  · rw [eq]; omega
  have := inc_val f (x:=x) (y:=y) (by omega); omega

theorem last_rank (f : Spec) :
    (Rank.K (format f):Int) = block f (f.prec) + block f (peak f) + 4*ticks f - 1 := by
  have h : (format f).hi-(format f).lo = (f.prec:Int)+(peak f:Int)+2 := by
    simp only [format]; omega
  have n := ticks_pos f
  have m : 0 < Rank.B (format f) := by have := base_eq f; omega
  have k : 0 < Rank.B (format f) * (((format f).hi-(format f).lo).toNat+2) :=
    Nat.mul_pos m (by omega)
  rw [Rank.K,Int.natCast_sub (by omega),Int.natCast_mul,base_eq,h,Int.natCast_add,
    Int.toNat_of_nonneg (by omega)]
  unfold block; grind

theorem rank_bounds (f : Spec) (h : e ≤ peak f + 1)
    (l : ticks f ≤ m) (u : m ≤ 2*ticks f) :
    -(Rank.K (format f):Int) < rank f (-block f e-m) ∧ rank f (-block f e-m) < 0 := by
  have step := block_mono f (i:=e) (j:=peak f+2) (by omega)
  rw [block_add,block_add] at step
  have nonneg (i : Nat) : 0 ≤ block f i := Int.mul_nonneg (by omega) (Int.le_of_lt (ticks_pos f))
  have := nonneg (f.prec); have := nonneg e; have := tick_size f
  rw [last_rank]; unfold rank; omega

theorem anchor_bounds (a : Anch f k) :
    0 < anchorRank f k ∧ anchorRank f k < (Rank.K (format f):Int) := by
  have nonneg (i : Nat) : 0 ≤ block f i := Int.mul_nonneg (by omega) (Int.le_of_lt (ticks_pos f))
  have := nonneg (f.prec); have := nonneg (peak f)
  have := drift a; have := tick_size f
  rw [last_rank]; unfold anchorRank; omega

def sum (f : Spec) (k x : Int) := val f x + Rank.val (format f) (anchorRank f k)
def lower (f : Spec) (a y : Int) :=
  let wall := Rank.wall (format f) 1 (rank f a - 1)
  wall < 2*y ∨ wall = 2*y ∧ Rank.even (format f) (rank f a)
def upper (f : Spec) (b y : Int) :=
  let wall := Rank.wall (format f) 1 (rank f b)
  2*y < wall ∨ 2*y = wall ∧ Rank.even (format f) (rank f b)

def Span (f : Spec) (k x a b : Int) :=
  Rank.span (format f) 1 (rank f a) (rank f b) (2*sum f k x)
def Hit (f : Spec) (k x a : Int) := Span f k x a a

theorem tests : Span f k x a b ↔ lower f a (sum f k x) ∧ upper f b (sum f k x) := Iff.rfl

theorem finite_guard (u : a ≤ b) : Span f k x a b ↔
    ∃ i, rank f a ≤ i ∧ i ≤ rank f b ∧ Rank.cell (format f) 1 i (2*sum f k x) :=
  (Rank.union (format f) (d:=1) (by decide) _ _ _ (by unfold rank; omega)).symm

theorem lower_mono (h : lower f a (sum f k x)) (v : x ≤ y) : lower f a (sum f k y) := by
  have := le_val f v
  simp only [lower,sum] at h ⊢; grind

theorem upper_mono (h : upper f b (sum f k y)) (v : x ≤ y) : upper f b (sum f k x) := by
  have := le_val f v
  simp only [upper,sum] at h ⊢; grind

theorem sum_bin (u : Anch f k) (e : Nat) (l : ticks f ≤ m) (h : m ≤ 2*ticks f) :
    sum f k (-block f e-m) = (ticks f+k-m*pow2 e)*unit f := by
  rw [sum,val_bin f e l h,val_anchor u]; grind

private theorem compare_scaled (x y : Int) (f : Spec) :
    (x*unit f < y*unit f ↔ x < y) ∧ (x*unit f = y*unit f ↔ x = y) := by
  have a := Int.mul_le_mul_iff_of_pos_right (b:=x) (c:=y) (unit_pos f)
  have b := Int.mul_le_mul_iff_of_pos_right (b:=y) (c:=x) (unit_pos f)
  omega

theorem lower_bin (f : Spec) (e : Nat) (l : ticks f ≤ m) (h : m < 2*ticks f) (z : Int) :
    lower f (-block f e-m) (z*unit f) ↔
      -pow2 e < 2*(z+m*pow2 e) ∨
      (-pow2 e = 2*(z+m*pow2 e) ∧ (-block f e-m)%2 = 0) := by
  let a := -block f e-m
  have w : Rank.wall (format f) 1 (rank f a-1) = (-2*(m*pow2 e)-pow2 e)*unit f := by
    rw [Rank.wall,Int.ofNat_one,Int.mul_one,show rank f a-1+1 = rank f a by omega,
      show rank f a-1 = rank f (-block f e-(m+1)) by unfold a rank; omega]
    change val f (-block f e-(m+1)) + val f (-block f e-m) = _
    rw [val_bin f e (by omega) (by omega),val_bin f e l (by omega)]
    grind
  simp only [lower,Rank.parity,rank_parity]
  rw [w,← Int.mul_assoc 2 z]
  have := compare_scaled (-2*(m*pow2 e)-pow2 e) (2*z) f
  omega

theorem upper_bin (f : Spec) (e : Nat) (l : ticks f < m) (h : m ≤ 2*ticks f) (z : Int) :
    upper f (-block f e-m) (z*unit f) ↔
      2*(z+m*pow2 e) < pow2 e ∨
      (2*(z+m*pow2 e) = pow2 e ∧ (-block f e-m)%2 = 0) := by
  let a := -block f e-m
  have w : Rank.wall (format f) 1 (rank f a) = (-2*(m*pow2 e)+pow2 e)*unit f := by
    rw [Rank.wall,Int.ofNat_one,Int.mul_one,
      show rank f a+1 = rank f (-block f e-(m-1)) by unfold a rank; omega]
    change val f (-block f e-m) + val f (-block f e-(m-1)) = _
    rw [val_bin f e (by omega) h,val_bin f e (by omega) (by omega)]
    grind
  simp only [upper,Rank.parity,rank_parity]
  rw [w,← Int.mul_assoc 2 z]
  have := compare_scaled (2*z) (-2*(m*pow2 e)+pow2 e) f
  omega

/-- Determine the complete fibre of an output by checking the candidate
input and both neighbours. The outside is excluded by monotonicity. -/
theorem singleton (u : Anch f k) {e d : Nat} {m n r : Int}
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


end Wiring.Rows
