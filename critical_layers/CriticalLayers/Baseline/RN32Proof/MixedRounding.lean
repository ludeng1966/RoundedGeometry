import RN32Proof.Binary64Ranks

open Lean.Grind Std
namespace RN.Mixed
set_option exponentiation.threshold 2048
set_option maxRecDepth 8192

/-- Ordered signed ranks in half-minimum-subnormal units. Numeric zero is
identified across both signs. These finite-rank searches are used only in
the interior range where neither infinity is reachable. -/
structure Format where
  last : Int
  code : Int → Int
  unit : Rat
  pos : 0 < unit
  nz : 0 < last
  inc : ∀ {i j}, i < j → code i < code j

def single : Format :=
  ⟨top,q,1/(2:Rat)^150,by decide +kernel,by decide,strict⟩
def double : Format :=
  ⟨top64,q64,1/(2:Rat)^1075,by decide +kernel,by decide,strict64⟩

namespace Format
def value (F : Format) (i : Int) := (F.code i : Rat)*F.unit

def first (F : Format) (x : Rat) (i : Int) :=
  decide (2*x < F.value i + F.value (i+1) ∨
    (2*x = F.value i + F.value (i+1) ∧ i%2 = 0))

def index (F : Format) (x : Rat) := lower (F.first x) (-F.last) F.last
def rn (F : Format) (x : Rat) := F.value (F.index x)

theorem mono (F : Format) {i j : Int} (h : i < j) : F.value i < F.value j :=
  (Field.IsOrdered.mul_lt_mul_iff_of_pos_right F.pos).mpr (Rat.intCast_lt_intCast.mpr (F.inc h))

theorem rank_spec (F : Format) (x : Rat) :
    -F.last ≤ F.index x ∧ F.index x ≤ F.last ∧ ∀ i, -F.last ≤ i → i < F.last →
    (F.index x ≤ i ↔ 2*x < F.value i + F.value (i+1) ∨
      (2*x = F.value i + F.value (i+1) ∧ i%2 = 0)) := by
  have inc : ∀ i j, i ≤ j → F.first x i → F.first x j := by
    intro i j h a
    by_cases eq : i = j
    · exact eq ▸ a
    have := F.mono (i:=i) (j:=j) (by omega)
    have := F.mono (i:=i+1) (j:=j+1) (by omega)
    simp only [first,decide_eq_true_eq] at a ⊢
    grind
  obtain ⟨l,u,h⟩ := lower_spec (F.first x) inc (-F.last) F.last (by have := F.nz; omega)
  refine ⟨l,u,?_⟩
  intro i il iu
  simpa only [index,first,decide_eq_true_eq] using (h i il iu).symm

/-- A checkable constant needs only its two adjacent midpoints, including
their parity. There is no evaluation of a native floating-point instruction. -/
theorem index_of_walls (F : Format) {x : Rat} {i : Int} (l : -F.last < i) (u : i < F.last)
    (below : F.first x (i-1) = false) (above : F.first x i = true) : F.index x = i := by
  have a := (F.rank_spec x).2.2 (i-1) (by omega) (by omega)
  have b := (F.rank_spec x).2.2 i (by omega) u
  simp only [first,decide_eq_false_iff_not,decide_eq_true_eq] at below above
  grind

theorem rank_window (F : Format) (x : Rat) {m : Int} (m0 : 0 < m) (ml : m < F.last)
    (low : F.value (-m) ≤ x) (high : x ≤ F.value m) :
    -m ≤ F.index x ∧ F.index x ≤ m := by
  have a := (F.rank_spec x).2.2 (-m-1) (by omega) (by omega)
  have b := (F.rank_spec x).2.2 m (by omega) ml
  rw [show -m-1+1 = -m by omega] at a
  have := F.mono (i:= -m-1) (j:= -m) (by omega)
  have := F.mono (i:=m) (j:=m+1) (by omega)
  grind

/-- Interior binades including both endpoints. The one-sided cases at ±m
avoid charging the (possibly doubled) spacing just outside the range. -/
theorem half_gap (F : Format) {x ε : Rat} {m : Int} (m0 : 0 < m) (ml : m < F.last)
    (low : F.value (-m) ≤ x) (high : x ≤ F.value m) (ne : 0 ≤ ε)
    (gap : ∀ j, -m ≤ j → j < m → F.value (j+1)-F.value j ≤ 2*ε) :
    x-ε ≤ F.rn x ∧ F.rn x ≤ x+ε := by
  obtain ⟨l,u⟩ := F.rank_window x m0 ml low high
  unfold rn
  constructor
  · by_cases edge : F.index x = m
    · rw [edge]; grind
    have := gap (F.index x) l (by omega)
    have := ((F.rank_spec x).2.2 (F.index x) (by omega) (by omega)).mp (by omega)
    grind
  by_cases edge : F.index x = -m
  · rw [edge]; grind
  have a := gap (F.index x-1) (by omega) (by omega)
  have b := (F.rank_spec x).2.2 (F.index x-1) (by omega) (by omega)
  rw [show F.index x-1+1 = F.index x by omega] at a b
  grind

/-- The result is at least as close as any other finite value. If the
competitor is equally close, the selected rank is even. We use ordered
midpoints instead of absolute values to expose the tie case. -/
theorem nearest_even (F : Format) (x : Rat) (j : Int) (jl : -F.last ≤ j) (ju : j ≤ F.last) :
    (j < F.index x →
      F.value j + F.rn x < 2*x ∨ (F.value j + F.rn x = 2*x ∧ F.index x%2 = 0)) ∧
    (F.index x < j →
      2*x < F.value j + F.rn x ∨ (F.value j + F.rn x = 2*x ∧ F.index x%2 = 0)) := by
  obtain ⟨l,u,h⟩ := F.rank_spec x
  unfold rn
  constructor
  · intro lt
    have lower : F.value j ≤ F.value (F.index x-1) := by
      by_cases eq : j = F.index x-1
      · rw [eq]; grind
      have := F.mono (i:=j) (j:=F.index x-1) (by omega); grind
    have w := h (F.index x-1) (by omega) (by omega)
    rw [show F.index x-1+1 = F.index x by omega] at w
    have : (F.index x-1)%2 = 0 ∨ F.index x%2 = 0 := by omega
    grind
  intro lt
  have upper : F.value (F.index x+1) ≤ F.value j := by
    by_cases eq : j = F.index x+1
    · rw [eq]; grind
    have := F.mono (i:=F.index x+1) (j:=j) (by omega); grind
  have := (h (F.index x) l (by omega)).mp (by omega)
  grind

end Format

private theorem pow_two_mono {m n : Nat} (h : m ≤ n) : (2:Int)^m ≤ 2^n := by
  induction n with
  | zero => rw [show m = 0 by omega]; omega
  | succ n ih =>
    by_cases e : m = n+1
    · rw [e]; omega
    have := ih (by omega)
    have p : 0 < (2:Int)^n := Int.pow_pos (by decide)
    rw [Int.pow_succ]
    omega

theorem step_bound (F : Format) {j : Int} {e u : Nat} (b : max 1 e ≤ u) {ε : Rat}
    (gap : F.code (j+1) = F.code j + stride e)
    (small : (((2:Int)^u : Int) : Rat)*F.unit ≤ 2*ε) :
    F.value (j+1)-F.value j ≤ 2*ε := by
  have t := Rat.mul_le_mul_of_nonneg_right (Rat.intCast_le_intCast.mpr
    (pow_two_mono b)) (show 0 ≤ F.unit by have := F.pos; grind)
  unfold Format.value
  rw [gap,Rat.intCast_add,Rat.add_mul]
  unfold stride
  grind

end RN.Mixed
