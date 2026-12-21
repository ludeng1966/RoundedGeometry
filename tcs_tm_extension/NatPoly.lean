/-! Univariate polynomials with natural coefficients as functions.
The envelope uses a closed numerical coefficient and a degree.
No asymptotic library or external complexity assumption is needed. -/
namespace Counting

inductive Poly : (Nat → Nat) → Prop
  | arg : Poly (fun n => n)
  | const (c : Nat) : Poly (fun _ => c)
  | add {f g} (x : Poly f) (y : Poly g) : Poly (fun n => f n + g n)
  | mul {f g} (x : Poly f) (y : Poly g) : Poly (fun n => f n * g n)

def Growth (f : Nat → Nat) (d : Nat) := ∀ n, f n ≤ f 1*(n+1)^d

theorem Poly.majorant {f : Nat → Nat} (u : Poly f) : ∃ d, Growth f d := by
  induction u with
  | arg => exact ⟨1,by intro n; simp⟩
  | const c => exact ⟨0,by intro n;simp⟩
  | @add f g _ _ x y =>
    obtain ⟨i,h⟩ := x; obtain ⟨j,k⟩ := y
    refine ⟨max i j,fun n => ?_⟩
    simp only [Nat.add_mul]
    exact Nat.add_le_add (Nat.le_trans (h n) (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_max_left ..))))
      (Nat.le_trans (k n) (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_max_right ..))))
  | @mul f g _ _ x y =>
    obtain ⟨i,h⟩ := x; obtain ⟨j,k⟩ := y
    refine ⟨i+j,fun n => ?_⟩
    have t := Nat.mul_le_mul (h n) (k n)
    rw [Nat.pow_add,Nat.mul_assoc,Nat.mul_left_comm (g 1),← Nat.mul_assoc]
    exact t

theorem Poly.mono {f : Nat → Nat} (u : Poly f) {m n : Nat} (h : m≤n) : f m≤f n := by
  induction u with
  | arg => exact h
  | const => exact Nat.le_refl _
  | add _ _ a b => exact Nat.add_le_add a b
  | mul _ _ a b => exact Nat.mul_le_mul a b

theorem Poly.comp {f g : Nat → Nat} (u : Poly f) (v : Poly g) :
    Poly (fun n => f (g n)) := by
  induction u with
  | arg => exact v
  | const => exact .const _
  | add _ _ a b => exact .add a b
  | mul _ _ a b => exact .mul a b

theorem Poly.pow {f : Nat → Nat} (u : Poly f) (d : Nat) : Poly (fun n => f n ^ d) := by
  induction d with
  | zero => simp only [Nat.pow_zero];exact .const _
  | succ d ih => simp only [Nat.pow_succ];exact .mul ih u

theorem Growth.add {f g : Nat → Nat} {d e : Nat} (a : Growth f d) (b : Growth g e) :
    Growth (fun n => f n+g n) (max d e) := by
  intro n
  simp only [Nat.add_mul]
  exact Nat.add_le_add (Nat.le_trans (a n) (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_max_left ..))))
    (Nat.le_trans (b n) (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_max_right ..))))

theorem Growth.mul {f g : Nat → Nat} {d e : Nat} (a : Growth f d) (b : Growth g e) :
    Growth (fun n => f n*g n) (d+e) := by
  intro n
  rw [Nat.pow_add,Nat.mul_assoc,Nat.mul_left_comm (g 1),← Nat.mul_assoc]
  exact Nat.mul_le_mul (a n) (b n)

structure Formula where
  eval : Nat → Nat
  degree : Nat
  polynomial : Poly eval
  bound : Growth eval degree

def Formula.arg : Formula := ⟨fun n => n,1,.arg,by intro n;simp⟩
def Formula.number (c : Nat) : Formula := ⟨fun _ => c,0,.const c,by intro n;simp⟩

def Formula.plus (x y : Formula) : Formula :=
  ⟨fun n => x.eval n + y.eval n,max x.degree y.degree,.add x.polynomial y.polynomial,
    x.bound.add y.bound⟩

def Formula.times (x y : Formula) : Formula :=
  ⟨fun n => x.eval n * y.eval n,x.degree+y.degree,.mul x.polynomial y.polynomial,
    x.bound.mul y.bound⟩

def Formula.spec (x : Formula) : Prop := Poly x.eval ∧ Growth x.eval x.degree
theorem Formula.certified (x : Formula) : x.spec := ⟨x.polynomial,x.bound⟩

end Counting
