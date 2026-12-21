import ChainQuery

/-! Index-addressed acyclic NAND programs and their translation to
the typed circuit in RoundedGeometry. -/
namespace Uniform
open Counting
variable {X Y Z : Type} {μ : X → Nat} {f g h : X → Nat} {m n k i j : Nat}
variable {E : Env X} {G : Env Y} {F : Env Z} {r : Y → X}
variable {u v w : X → Word} {x : X} {s : Bank}
variable {a b : X → Bool}
open Wiring.Rows
variable {A B : Type} {enc : A → Word} {src : B → Word} {r₁ r₂ : A → Nat}
open Wiring.Rows.Circuit
variable {d e l o : Nat} {R S : Nat → Nat × Nat} {ξ : Bits}

theorem div_next (j k : Nat) (h : 0<k) :
    (if (j/k+1)*k ≤ j+1 then j/k+1 else j/k) = (j+1)/k := by
  have a := (Nat.div_lt_iff_lt_mul h).mp (Nat.lt_succ_self (j/k))
  change j < (j/k+1)*k at a
  split
  · apply Eq.symm
    apply Nat.div_eq_of_lt_le (by assumption)
    rw [Nat.succ_mul]; omega
  apply Eq.symm
  exact Nat.div_eq_of_lt_le (Nat.le_trans (Nat.div_mul_le_self _ _) (Nat.le_succ _)) (by omega)

theorem Num.div (p : Num E f) (q : Num E g) (l : ∀ x, 0<g x) :
    Num E (fun x => f x/g x) := by
  apply Num.loop (v:=fun x j => j/g x) p ((Num.const 0).eq (by simp)) p.size
    (fun _ _ h => Nat.le_trans (Nat.div_le_self ..) h)
  intro Y G r j e _ a b
  apply (((b.succ.mul (q.lift e)).le a.succ).choose b.succ b).eq
  intro y; simpa only [decide_eq_true_eq] using div_next (j y) (g (r y)) (l _)

theorem Num.mod (p : Num E f) (q : Num E g) (l : ∀ x, 0<g x) :
    Num E (fun x => f x%g x) :=
  (p.sub (q.mul (p.div q l))).eq (fun _ => Nat.mod_eq_sub_mul_div.symm)

abbrev Gates := Nat → Nat × Nat

def run (R : Gates) (n : Nat) (ξ : Bits) : Nat → Bits
  | 0 => ξ
  | j+1 =>
    let w := run R n ξ j
    put (n+j) (output w (R j).1 (R j).2) w

def Earlier (R : Gates) (n k : Nat) :=
  ∀ j, j<k → (R j).1<n+j ∧ (R j).2<n+j

theorem Earlier.take (a : Earlier R n k) (h : l≤k) : Earlier R n l :=
  fun j b => a j (Nat.lt_of_lt_of_le b h)

theorem run_before (R : Gates) (n : Nat) (ξ : Bits) (k : Nat) (e : j<n) :
    run R n ξ k j = ξ j := by
  induction k with
  | zero => rfl
  | succ k ih => simp [run,put,show j≠n+k by omega,ih]

theorem run_eq (x : Bits) (n : Nat) (e : ∀ j, j<k → R j=S j) :
    run R n x k = run S n x k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [run,run,ih (fun j l => e j (by omega)),e _ (by omega)]

theorem run_split (R : Gates) (n : Nat) (ξ : Bits) (k l : Nat) :
    run R n ξ (k+l) = run (fun j => R (k+j)) (n+k) (run R n ξ k) l := by
  induction l with
  | zero => rfl
  | succ l ih =>
    rw [Nat.add_succ,run,ih]
    conv => rhs; rw [run]
    simp [Nat.add_assoc]

theorem run_stable (R : Gates) (n : Nat) (ξ : Bits) (e : j<n+l) (h : l≤k) :
    run R n ξ k j = run R n ξ l j := by
  rw [← Nat.add_sub_of_le h,run_split,run_before _ _ _ _ e]

def asNet (R : Gates) (n : Nat) : (k : Nat) → Earlier R n k → Net n (n+k)
  | 0,_ => .inputs
  | k+1,h => .nand (asNet R n k (h.take (Nat.le_succ _)))
      ⟨(R k).1,(h k (Nat.lt_succ_self _)).1⟩ ⟨(R k).2,(h k (Nat.lt_succ_self _)).2⟩

theorem net_eval (R : Gates) (n k : Nat) (h : Earlier R n k) (ξ : Bits) :
    eval (asNet R n k h) ξ = run R n ξ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [asNet,eval,run,ih]

theorem clauses (R : Gates) (n k : Nat) (h : Earlier R n k) :
    (table (asNet R n k h)).m=3*k := by
  have := table_size (asNet R n k h);omega

theorem table_read (R : Gates) (n k : Nat) (h : Earlier R n k) (z : j<3*k) (i : Nat) :
    (table (asNet R n k h)).lit j i =
      rule (n+j/3) (R (j/3)).1 (R (j/3)).2 (j%3) i := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [asNet,table,extend]
    dsimp only
    rw [clauses]
    split
    · exact ih _ (by omega)
    simp only [show j/3=k by omega,show j%3=j-3*k by omega]; rfl

end Uniform
