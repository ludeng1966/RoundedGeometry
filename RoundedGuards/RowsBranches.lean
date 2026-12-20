import RowsCircuit
open Lean.Grind Std RN Margin
namespace Wiring.Rows.Branch

/-! Binary accepting paths, with one transition per guess, per disjoint
choice and per literal inspection. Depth is a bound along a single path.
The expanded tree is a semantics, not the storage used for a verifier.
The cost of fetching a literal or bit on a sequential tape is external. -/
inductive Tree where
  | endAt (yes : Bool)
  | split (left right : Tree)
  | test (bit : Bool) (yes no : Tree)

open Tree
def ways : Tree → Nat
  | .endAt b => b.toNat
  | .split s t => ways s + ways t
  | .test b s t => if b then ways s else ways t
def depth : Tree → Nat
  | .endAt _ => 0
  | .split s t | .test _ s t => max (depth s) (depth t) + 1

def guess : Nat → (Bits → Tree) → Tree
  | 0,k => k (fun _ => true)
  | n+1,k => split (guess n (fun v => k (put n false v))) (guess n (fun v => k (put n true v)))
theorem guess_count (n : Nat) (k : Bits → Tree) :
    ways (guess n k) = weight n (fun v => ways (k v)) := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih => rw [guess,ways,weight_step,ih,ih]
theorem guess_depth (n : Nat) (k : Bits → Tree) (d : Nat) (h : ∀ v, depth (k v) ≤ d) :
    depth (guess n k) ≤ n+d := by
  induction n generalizing k with
  | zero => simpa [guess] using h (fun _ => true)
  | succ n ih =>
    rw [guess,depth]
    have := ih (fun v => k (put n false v)) (fun v => h _)
    have := ih (fun v => k (put n true v)) (fun v => h _)
    omega

def pick : Nat → (Nat → Tree) → Tree
  | 0,_ => endAt false
  | n+1,k => split (pick n k) (k n)
theorem pick_count (n : Nat) (k : Nat → Tree) :
    ways (pick n k) = total n (fun i => ways (k i)) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pick,ways,total_succ,ih]
theorem pick_depth (n : Nat) (k : Nat → Tree) (d : Nat) (h : ∀ i, i < n → depth (k i) ≤ d) :
    depth (pick n k) ≤ n+d := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    rw [pick,depth]
    have := ih (fun i a => h i (by omega))
    have := h n (by omega)
    omega

def inspect (p : Mark → Bool) (s t : Tree) : List Mark → Tree
  | [] => t
  | x::xs => test (p x) s (inspect p s t xs)
theorem inspect_count (p : Mark → Bool) (s t : Tree) (L : List Mark) :
    ways (inspect p s t L) = if L.any p then ways s else ways t := by
  induction L with
  | nil => rfl
  | cons x xs ih => cases e : p x <;> simp [inspect,ways,e,ih]
theorem inspect_depth (p : Mark → Bool) (s t : Tree) (L : List Mark) :
    depth (inspect p s t L) ≤ L.length + max (depth s) (depth t) := by
  induction L with
  | nil => simp [inspect]; omega
  | cons x xs ih => rw [inspect,depth,List.length_cons]; omega

def every (p : Mark → Bool) (rows : Nat → List Mark) : Nat → Tree
  | 0 => endAt true
  | n+1 => inspect p (every p rows n) (endAt false) (rows n)
theorem every_count (p : Mark → Bool) (rows : Nat → List Mark) (m : Nat) :
    ways (every p rows m) = ((List.range m).all (fun i => (rows i).any p)).toNat := by
  induction m with
  | zero => rfl
  | succ n ih =>
    rw [every,inspect_count,ih,List.range_succ,List.all_append]
    cases h : (rows n).any p <;> simp [ways,h]
theorem every_depth (p : Mark → Bool) (rows : Nat → List Mark) (m w : Nat)
    (h : ∀ i, i < m → (rows i).length ≤ w) :
    depth (every p rows m) ≤ m*w := by
  induction m with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    rw [every,Nat.succ_mul]
    have := ih (fun i a => h i (by omega))
    have := h n (by omega)
    apply Nat.le_trans (inspect_depth _ _ _ _)
    rw [depth]; omega

/-- A fresh accepting branch for every active cut except the first. -/
def extra (p : Mark → Bool) : Bool → List Mark → Tree
  | _,[] => endAt false
  | seen,x::xs => test (p x)
      (split (endAt seen) (extra p true xs)) (extra p seen xs)
theorem extra_count (p : Mark → Bool) (seen : Bool) (L : List Mark) :
    ways (extra p seen L) = (L.filter p).length - (!seen).toNat := by
  induction L generalizing seen with
  | nil => simp [ways,extra]
  | cons x xs ih =>
    cases h : p x <;> cases seen <;> simp [ways,extra,h,ih] <;> omega
theorem extra_depth (p : Mark → Bool) (seen : Bool) (L : List Mark) :
    depth (extra p seen L) ≤ 2*L.length := by
  induction L generalizing seen with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    rw [extra,depth,depth,depth,List.length_cons]
    have := ih true; have := ih seen; omega

def slice (f : Spec) (v : Bits) := split (endAt true) (split
  (every (active v) (f.cuts 0) f.d)
  (pick f.d (fun i => extra (active v) false (f.cuts 0 i))))
def parallel (f : Spec) := guess f.r (slice f)

theorem slice_count (f : Spec) (v : Bits) : ways (slice f v) = pieces f v := by
  have eq (i : Nat) : (f.cuts 0 i).any (active v) = decide (0 < g f v i) := by
    apply Bool.eq_iff_iff.mpr
    simp [g,List.any_eq_true,List.length_pos_iff_exists_mem]
  simp only [slice,ways,every_count,pick_count,extra_count,pieces,severed,eq,g]
  simp [Nat.add_assoc]

variable {F : Type} [LE F] [LT F] [IsLinearOrder F] [LawfulOrderLT F] [Field F] [OrderedRing F]

theorem parallel_verifier (complete : CompleteD F) {f : Spec} {w : Nat}
    (h : Parallel f w) (σ : Bool) :
    Answer F f σ (ways (parallel f)) ∧ depth (parallel f) ≤ f.r + f.d*w + f.d + 2*w + 2 := by
  refine ⟨?_,?_⟩
  · simp only [answer_iff complete,parallel,guess_count,slice_count,parallel_total h]
  apply Nat.le_trans (guess_depth _ _ (f.d*w + f.d + 2*w + 2) _) (by omega)
  intro v
  have := every_depth (active v) (f.cuts 0) f.d w h.2.2
  have := pick_depth f.d (fun i => extra (active v) false (f.cuts 0 i)) (2*w)
    (fun i a => Nat.le_trans (extra_depth _ _ _) (Nat.mul_le_mul_left _ (h.2.2 i a)))
  rw [slice,depth,depth,depth]
  omega

def rows (A : CNF) (c : Nat) := (List.range 3).map (A.lit c)
def models (A : CNF) := guess A.r (fun v => every (CNF.holds v) (rows A) A.m)
def misses (A : CNF) := guess A.r (fun v => pick A.m (fun c =>
  inspect (CNF.holds v) (endAt false) (endAt true) (rows A c)))
def allWords (A : CNF) := guess A.r (fun _ => endAt true)
theorem models_ok (A : CNF) : ways (models A) = A.K ∧ depth (models A) ≤ A.r + 3*A.m := by
  refine ⟨?_,guess_depth _ _ _ (fun v => ?_)⟩
  · simp [models,guess_count,every_count,rows,CNF.K,CNF.sat,CNF.clause,count,Function.comp_def]
  rw [Nat.mul_comm]
  exact every_depth _ _ _ _ (by simp [rows])
theorem misses_ok (A : CNF) : ways (misses A) = A.offset ∧ depth (misses A) ≤ A.r + A.m + 3 := by
  constructor
  · rw [misses,guess_count,← CNF.mask_offset]
    apply ext_weight; intro v
    rw [pick_count,CNF.failed]
    apply total_ext
    intro c _
    rw [inspect_count,rows,List.any_map]
    change (if A.clause c v then _ else _) = _
    cases A.clause c v <;> rfl
  rw [Nat.add_assoc]
  apply guess_depth; intro v; apply pick_depth; intro c _
  apply Nat.le_trans (inspect_depth _ _ _ _)
  simp [rows,depth]
theorem all_ok (A : CNF) : ways (allWords A) = 2^A.r ∧ depth (allWords A) ≤ A.r := by
  constructor
  · rw [allWords,guess_count,← gray_weight,total_const]; exact Nat.mul_one _
  simpa [allWords] using guess_depth A.r (fun _ => endAt true) 0 (fun _ => Nat.le_refl _)

def positive (A : CNF) := split (split (split (endAt true) (endAt true)) (misses A)) (models A)
def negative (A : CNF) (counter : Tree) := split (allWords A) counter

/-- No external addition closure, counting offsets, or #SAT witnesses
are needed. The only hypothetical accepting tree is the two-pillar one. -/
theorem gap (complete : CompleteD F) (A : CNF) (σ : Bool) (counter : Tree)
    (correct : Answer F (A.chain 2 (by decide)) σ (ways counter)) :
    ways (positive A) = ways (negative A counter) + (decide (0 < A.K)).toNat ∧
    depth (positive A) ≤ A.r + 3*A.m + 3 ∧
    depth (negative A counter) ≤ max A.r (depth counter) + 1 := by
  have q := A.serial_identity complete correct
  have := (models_ok A).2; have := (misses_ok A).2; have := (all_ok A).2
  have := A.nonempty
  simp only [positive,negative,ways,depth,(misses_ok A).1,(models_ok A).1,(all_ok A).1,
    Bool.toNat_true]
  omega

theorem circuit_gap (complete : CompleteD F) {r n : Nat} (N : Circuit.Net r n) (o : Fin n)
    (σ : Bool) (counter : Tree)
    (correct : Answer F ((Circuit.formula N o).chain 2 (by decide)) σ (ways counter)) :
    let A := Circuit.formula N o
    ways (positive A) = ways (negative A counter) + (decide (0 < Circuit.accepted N o)).toNat ∧
    depth (positive A) ≤ 10*n + 6 ∧
    depth (negative A counter) ≤ max n (depth counter) + 1 := by
  obtain ⟨u,v,w⟩ := gap complete _ σ _ correct
  rw [Circuit.parsimonious] at u
  have := Circuit.table_size N
  simp only [Circuit.formula] at v w
  exact ⟨u,by simp only [Circuit.formula] at *; omega,w⟩

end Wiring.Rows.Branch
