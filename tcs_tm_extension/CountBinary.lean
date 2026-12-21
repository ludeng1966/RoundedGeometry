import BinTools

/-! An integer output of a binary polynomial-time computation is a
path count: guess an ordinal smaller than the output. -/
namespace Uniform
open Counting
variable {X Y Z : Type} {μ : X → Nat} {f g h : X → Nat} {m n k i j : Nat}
variable {E : Env X} {G : Env Y} {F : Env Z} {r : Y → X}
variable {u v w : X → Word} {x : X} {s : Bank}
variable {a b : X → Bool}
open Wiring.Rows
variable {A B : Type} {enc : A → Word} {src : B → Word} {r₁ r₂ : A → Nat}
variable {t t₁ t₂ : A → Word → Bool}

def Numeric (enc : A → Word) (f : A → Nat) :=
  ∀ {Y : Type} {G : Env Y} {x : Y → A}, Calc G (fun y => enc (x y)) →
    Binary G (fun y => f (x y))

theorem threshold (r x : Nat) :
    tally r (fun w => decide (val w < x)) = min (2^r) x := by
  induction r generalizing x with
  | zero =>
    cases x <;> rfl
  | succ r ih =>
    rw [tally_step]
    have z : tally r (fun w => decide (val (w++[false]) < x)) =
        tally r (fun w => decide (val w<x)) := by
      apply tally_eq; intro w l; simp [val_append]
    have o : tally r (fun w => decide (val (w++[true]) < x)) =
        tally r (fun w => decide (val w<x-2^r)) := by
      apply tally_eq; intro w l; simp [val_append,l];omega
    rw [z,o,ih,ih,Nat.pow_succ];omega

theorem Numeric.bound (p : Numeric enc r₁) :
    ∃ q, Poly q ∧ ∀ x, r₁ x < 2^(q (enc x).length) := by
  obtain ⟨g,t,h⟩ := (p (x:=id) (read_input enc (fun _ => []))).fits
  obtain ⟨q,v,l⟩ := t.size
  exact ⟨q,v,fun x => Nat.lt_of_lt_of_le (h x) (Nat.pow_le_pow_right (by decide) (l x))⟩

theorem Numeric.counts (p : Numeric enc r₁) : Counts enc r₁ := by
  obtain ⟨q,v,h⟩ := p.bound
  refine ⟨fun x => q (enc x).length,fun x w => decide (val w < r₁ x),?_,?_,?_⟩
  · intro Y G x g; exact g.length.poly v
  · intro Y G x w a b _
    exact b.val.lt (p (x:=x) a)
  intro x
  rw [threshold,Nat.min_eq_right (Nat.le_of_lt (h x))]

theorem Numeric.output (p : Numeric enc r₁) :
    ∃ q, Poly q ∧ (∀ x, r₁ x < 2^(q (enc x).length)) ∧
    Computes enc (fun x => digits (q (enc x).length) (r₁ x)) := by
  obtain ⟨q,v,h⟩ := p.bound
  refine ⟨q,v,h,Fast.machine ?_⟩
  intro Y G x g
  exact (p (x:=x) g).fixed (g.length.poly v) (fun y => h _)

end Uniform
