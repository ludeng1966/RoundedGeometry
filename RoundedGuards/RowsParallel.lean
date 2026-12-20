import RowsSerial
namespace Wiring.Rows
variable {f : Spec} {j w i : Nat}

def Parallel (f : Spec) (w : Nat) :=
  f.m = 1 ∧ f.b = 0 ∧ ∀ i, i < f.d → (f.cuts 0 i).length ≤ w
def g (f : Spec) (v : Bits) (i : Nat) := ((f.cuts 0 i).filter (active v)).length
def severed (f : Spec) (v : Bits) :=
  (List.range f.d).all fun i => decide (0 < g f v i)
def pieces (f : Spec) (v : Bits) :=
  1 + (severed f v).toNat + total f.d (fun i => g f v i - 1)

theorem cut_count (f : Spec) (j i : Nat) :
    (holes f j 0 i).length = g f (gray j) i := by simp [holes,g]
theorem broken_eq (f : Spec) (j : Nat) : broken f j 0 = severed f (gray j) := by
  simp only [broken,severed,cut_count]
theorem parallel_slice (a : Parallel f w) (j : Nat) :
    remaining f.b (failures f j) + trapped f j = pieces f (gray j) := by
  simp only [remaining,a.2.1,failures,trapped,a.1,loss,total_succ,total_zero,cut_count,
    broken_eq,pieces]
  simp [Nat.add_comm]
theorem parallel_total (a : Parallel f w) :
    formulaCount f = weight f.r (pieces f) := by
  have b : buses f = [] := by simp [buses,a.2.1]
  rw [formulaCount,b,List.length_nil,Nat.zero_add,← gray_weight]
  exact total_ext (fun j _ => parallel_slice a j)

theorem total_le {n w : Nat} {h : Nat → Nat} (a : ∀ i, i < n → h i ≤ w) :
    total n h ≤ n*w := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [total_succ,Nat.succ_mul]
    exact Nat.add_le_add (ih (fun i h => a i (by omega))) (a n (by omega))
theorem g_le (a : Parallel f w) (v : Bits) (h : i < f.d) : g f v i ≤ w :=
  Nat.le_trans (List.length_filter_le _ _) (a.2.2 i h)
theorem piece_bound (a : Parallel f w) (v : Bits) : pieces f v ≤ 2 + f.d*w := by
  have e := total_le (n:=f.d) (w:=w) (h:=fun i => g f v i-1)
    (fun i h => by have := g_le a v h; omega)
  unfold pieces; cases severed f v <;> simp <;> omega

def accepts (f : Spec) (j i : Nat) := decide (i < pieces f (gray j))
theorem below (n k : Nat) (l : k ≤ n) :
    total n (fun i => (decide (i < k)).toNat) = k := by
  induction n generalizing k with
  | zero => simp; omega
  | succ n ih =>
    rw [total_succ]
    by_cases h : k ≤ n
    · rw [ih k h]; simp [show ¬ n < k by omega]
    have e : total n (fun i => (decide (i<k)).toNat) = total n (fun _ => 1) :=
      total_ext fun i b => by simp [show i < k by omega]
    rw [e,total_const]; simp [show n<k by omega]; omega

/-- Fixed-range witnesses (j,a), including the width-zero case. -/
theorem witnesses (a : Parallel f w) :
    formulaCount f = total (2^f.r) (fun j =>
      total (2+f.d*w) (fun i => (accepts f j i).toNat)) := by
  rw [parallel_total a,← gray_weight]
  exact total_ext (fun j _ => (below _ _ (piece_bound a (gray j))).symm)

def noEmpty (f : Spec) := (List.range f.d).all fun i => !((f.cuts 0 i).isEmpty)
def unitMask (f : Spec) (i : Nat) (b : Bool) :=
  (List.range f.d).all fun l => (f.cuts 0 l).all fun t => decide (t.bit=i → b≠t.prime)
def easyParallel (f : Spec) :=
  2^f.r + if noEmpty f then choices (unitMask f) f.r else 0

theorem unit_row (v : Bits) (a : Parallel f 1) (h : i < f.d) :
    0 < g f v i ↔ (f.cuts 0 i).isEmpty = false ∧
      ∀ t ∈ f.cuts 0 i, v t.bit ≠ t.prime := by
  have b := a.2.2 _ h
  unfold g
  cases e : f.cuts 0 i with
  | nil => simp
  | cons t l =>
    rw [e,List.length_cons] at b
    have d : l = [] := List.length_eq_zero_iff.mp (by omega)
    rw [d]
    by_cases u : active v t = true <;> simp [u] <;> simpa [active] using u

theorem unit_iff (a : Parallel f 1) (v : Bits) :
    severed f v = (noEmpty f && matchesAll (unitMask f) v f.r) := by
  apply Bool.eq_iff_iff.mpr
  simp only [severed,List.all_eq_true,List.mem_range,decide_eq_true_eq,noEmpty,Bool.not_eq_true',
    Bool.and_eq_true,matchesAll,unitMask]
  constructor
  · intro h
    refine ⟨fun i b => ((unit_row v a b).mp (h i b)).1,?_⟩
    intro k _ i b t m e; subst k
    exact ((unit_row v a b).mp (h i b)).2 t m
  rintro ⟨h,d⟩ i b
  exact (unit_row v a b).mpr ⟨h i b,fun t m => d _ (f.scope 0 f.blocks i b t m) i b t m rfl⟩

theorem easy_count (a : Parallel f 1) : formulaCount f = easyParallel f := by
  have e (v : Bits) : total f.d (fun i => g f v i - 1) = 0 :=
    (total_zero_iff _ _).mpr (fun i h => by have := g_le a v h; omega)
  rw [parallel_total a]
  unfold pieces
  simp only [e,Nat.add_zero,unit_iff a,weight_add,easyParallel]
  have one : weight f.r (fun _ => 1) = 2^f.r := by rw [← gray_weight,total_const,Nat.mul_one]
  rw [one]; split
  · rename_i h; simp only [h,Bool.true_and]; exact congrArg _ (choices_count _ _)
  rename_i h; simp only [Bool.not_eq_true] at h
  simp only [h,Bool.false_and,Bool.toNat_false]
  rw [← gray_weight,total_const,Nat.mul_zero]

end Wiring.Rows
