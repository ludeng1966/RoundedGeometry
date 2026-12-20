import RowsParallel
namespace Wiring.Rows
def force (x y : Nat) (i : Nat) (b : Bool) := decide ((i=x ∨ i=y) → b=true)

theorem force_count {r x y : Nat} (a : x < r) (b : y < r) (d : x ≠ y) :
    4 * count r (fun v => v x && v y) = 2^r := by
  have eq (v : Bits) : (v x && v y) = matchesAll (force x y) v r := by
    apply Bool.eq_iff_iff.mpr
    simp only [matchesAll,force,Bool.and_eq_true,List.all_eq_true,List.mem_range,decide_eq_true_eq]
    exact ⟨fun h i _ e => by rcases e with rfl|rfl; exact h.1; exact h.2,
      fun h => ⟨h x a (.inl rfl),h y b (.inr rfl)⟩⟩
  rw [funext eq,choices_count]
  have factor (n : Nat) :
      (if x<n then 2 else 1)*(if y<n then 2 else 1)*choices (force x y) n = 2^n := by
    induction n with
    | zero => simp [choices]
    | succ n ih =>
      rw [choices,Nat.pow_succ]
      by_cases h : n=x
      · subst n
        simp [force,d] at ih ⊢
        split at ih <;> split <;> omega
      by_cases k : n=y
      · subst n
        simp [force,Ne.symm d] at ih ⊢
        split at ih <;> split <;> omega
      simp [force,h,k,show (x < n+1) = (x < n) by apply propext; omega,
        show (y < n+1) = (y < n) by apply propext; omega]
      rw [← ih, Nat.mul_assoc _ (choices _ _) 2]
  simpa only [a,b,↓reduceIte] using factor r

structure Mono where
  r : Nat
  m : Nat
  x : Nat → Nat
  y : Nat → Nat
  vars : 0 < r
  nonempty : 0 < m
  bound : ∀ c, c < m → x c < r ∧ y c < r

namespace Mono
variable (A : Mono)
def marks (c : Nat) : List Mark :=
  if A.x c = A.y c then [⟨A.x c,false⟩] else [⟨A.x c,false⟩,⟨A.y c,false⟩]
def rows : Spec where
  r := A.r
  prec := precision A.r A.m 1
  m := 1
  d := A.m
  b := 0
  cuts _ := A.marks
  vars := A.vars
  blocks := Nat.le_refl _
  lanes := A.nonempty
  terms := by decide
  large := by have := (precision_ok A.r A.m 1).1; omega
  tall := (precision_ok _ _ _).2.1
  scope := by
    intro _ _ c b t m; have := A.bound c b
    unfold marks at m; split at m <;> simp at m <;> grind
  unique := by
    intro _ _ i _; unfold marks; split <;> simp_all

def sat (v : Bits) := (List.range A.m).all (fun i => v (A.x i) || v (A.y i))
def K := count A.r A.sat
def a2 := total A.m (fun i => (decide (A.x i ≠ A.y i)).toNat)
def offset := 2^A.r + A.a2 * 2^A.r / 4

theorem width {w : Nat} (u : 2 ≤ w) : Parallel A.rows w := by
  refine ⟨rfl,rfl,?_⟩
  intro i _
  change (A.marks i).length ≤ w
  unfold marks; split <;> simp <;> omega

theorem cuts_eq (v : Bits) (i : Nat) :
    (0 < g A.rows v i ↔ (v (A.x i) || v (A.y i)) = true) ∧
    g A.rows v i - 1 =
      if A.x i = A.y i then 0 else (v (A.x i) && v (A.y i)).toNat := by
  change (0 < ((A.marks i).filter (active v)).length ↔ _) ∧
    ((A.marks i).filter (active v)).length - 1 = _
  by_cases h : A.x i = A.y i
  · cases e : v (A.y i) <;> simp [marks,h,active,e]
  cases e : v (A.x i) <;> cases r : v (A.y i) <;> simp [marks,h,active,e,r]

theorem sat_eq (v : Bits) : severed A.rows v = A.sat v := by
  apply Bool.eq_iff_iff.mpr
  simp only [severed,List.all_eq_true,decide_eq_true_eq,sat]
  exact forall_congr' (fun i => imp_congr_right fun _ => (A.cuts_eq v i).1)

theorem middle_total :
    4 * weight A.r (fun v => total A.m (fun i => g A.rows v i - 1)) =
      A.a2 * 2^A.r := by
  rw [← gray_weight,total_swap,a2]
  have aux (n : Nat) (l : n ≤ A.m) :
      4 * total n (fun i => total (2^A.r) (fun j => g A.rows (gray j) i - 1)) =
        total n (fun i => (decide (A.x i ≠ A.y i)).toNat) * 2^A.r := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [total_succ,total_succ,Nat.mul_add,Nat.add_mul,ih (by omega)]
      congr 1
      by_cases e : A.x n = A.y n
      · simp only [fun v => (A.cuts_eq v n).2,e,↓reduceIte,total_const]
        simp
      simp only [fun v => (A.cuts_eq v n).2,ite_eq_right e,decide_eq_true e,Bool.toNat_true,
        Nat.one_mul]
      obtain ⟨a,b⟩ := A.bound n l
      rw [gray_weight A.r (fun v => (v (A.x n) && v (A.y n)).toNat)]
      exact force_count a b e
  exact aux _ (Nat.le_refl _)

theorem counts : formulaCount A.rows = A.offset + A.K := by
  rw [parallel_total (A.width (Nat.le_refl 2))]
  change weight A.r (pieces A.rows) = _
  unfold pieces
  simp only [weight_add,A.sat_eq]
  have w : weight A.r (fun _ => 1) = 2^A.r := by rw [← gray_weight,total_const,Nat.mul_one]
  rw [w]
  have h := A.middle_total
  rw [show A.rows.d = A.m from rfl]
  unfold offset K count; omega

end Mono
end Wiring.Rows
