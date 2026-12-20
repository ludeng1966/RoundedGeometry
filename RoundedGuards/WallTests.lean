import RankUnits

namespace Wiring.Frame
open Pillar
variable {f : Formula} {i j e : Nat} {a b k x y z m n : Int}

/-- Actual half-step wall tests, in the Rank module's subnormal units. -/
def sum (f : Formula) (k x : Int) := val f x + Rank.val (format f) (anchorRank f k)
def lower (f : Formula) (a y : Int) :=
  let wall := Rank.wall (format f) 1 (rank f a - 1)
  wall < 2*y ∨ wall = 2*y ∧ Rank.even (format f) (rank f a)
def upper (f : Formula) (b y : Int) :=
  let wall := Rank.wall (format f) 1 (rank f b)
  2*y < wall ∨ 2*y = wall ∧ Rank.even (format f) (rank f b)

def Span (f : Formula) (k x a b : Int) :=
  Rank.span (format f) 1 (rank f a) (rank f b) (2*sum f k x)
def Hit (f : Formula) (k x a : Int) := Span f k x a a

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

theorem sum_bin (u : Anchor f k) (e : Nat) (l : ticks f ≤ m) (h : m ≤ 2*ticks f) :
    sum f k (-block f e-m) = (ticks f+k-m*pow2 e)*unit f := by
  rw [sum,val_bin f e l h,val_anchor u]; grind

private theorem compare_scaled (x y : Int) (f : Formula) :
    (x*unit f < y*unit f ↔ x < y) ∧ (x*unit f = y*unit f ↔ x = y) := by
  have a := Int.mul_le_mul_iff_of_pos_right (b:=x) (c:=y) (unit_pos f)
  have b := Int.mul_le_mul_iff_of_pos_right (b:=y) (c:=x) (unit_pos f)
  omega

theorem lower_bin (f : Formula) (e : Nat) (l : ticks f ≤ m) (h : m < 2*ticks f) (z : Int) :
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

theorem upper_bin (f : Formula) (e : Nat) (l : ticks f < m) (h : m ≤ 2*ticks f) (z : Int) :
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

/-- A singleton with a unique input preimage determines both monotone
thresholds, including their endpoint flags. -/
theorem unique_threshold (only : ∀ x, Hit f k x a ↔ x = z) (x : Int) :
    (lower f a (sum f k x) ↔ z ≤ x) ∧ (upper f a (sum f k x) ↔ x ≤ z) := by
  obtain ⟨lo,hi⟩ := tests.mp ((only z).mpr rfl)
  constructor
  · refine ⟨fun p => ?_,lower_mono lo⟩
    by_cases e : x ≤ z
    · have := (only x).mp (tests.mpr ⟨p,upper_mono hi e⟩)
      omega
    omega
  refine ⟨fun p => ?_,upper_mono hi⟩
  by_cases e : z ≤ x
  · have := (only x).mp (tests.mpr ⟨lower_mono lo e,p⟩)
    omega
  omega

end Wiring.Frame
