import ReturnView
import CountMachine

/-! The time bound is additive across calls. The cost of popping
a frame is paid by the transition that generated it. -/
namespace Uniform
open Counting
variable {X Y Z : Type} {μ : X → Nat} {f g h : X → Nat} {m n k i j : Nat}
variable {E : Env X} {G : Env Y} {F : Env Z} {r : Y → X}
variable {u v w : X → Word} {x : X} {s : Bank}
variable {a b : X → Bool}
namespace Return
variable {w₀ z u₀ f₀ g₀ h₀ k₀ l₀ : Word}
variable {α : X → Action} {R : Word → Word → Action → Prop} {c : Code} {t : Nat → Nat}
variable {d q y z' : Word} {B : Nat}

inductive Eval (R : Rule) (d : Word) (B : Nat) : Word → Word → Nat → Prop where
  | leaf {q y : Word} : q.length ≤ B → R d q (done y) → Eval R d B q y 1
  | call {q y z u f : Word} {n m : Nat} : q.length ≤ B → R d q (invoke u f) →
      Eval R d B u y n → Eval R d B (f++y) z m → Eval R d B q z (n+m+1)
  | more {q y : Word} {n m : Nat} : Eval R d B q y n → n ≤ m → Eval R d B q y m

def execute (c : Code) := Code.loop (Uniform.more 1) (c ;; dispatch)

abbrev Context := Option (Word × Word)
def pending : Context → Word
  | none => []
  | some (f,l) => bury f l

def after (d y : Word) : Context → Bank
  | none => ended d y
  | some (f,l) => fresh d (f++y) l

def debt : Context → Nat
  | none => 0
  | some (f,_) => 5*f.length

theorem resume (d q y : Word) (k : Context) :
    Runs dispatch (ready d q (pending k) (done y)) (after d y k)
      (price q (done y)+debt k) := by
  cases k with
  | none => exact finish d q y
  | some p => exact ascend d q p.2 y p.1

theorem Eval.run (e : Eval R d B q y n) (p : Poly t) (v : Implements R c t)
    (k : Context) {s : Bank} {m : Nat} (r : Runs (execute c) (after d y k) s m) :
    Runs (execute c) (fresh d q (pending k)) s (n*t (d.length+B)+debt k+m) := by
  induction e generalizing k m with
  | @leaf q y l h =>
    obtain ⟨j,w,a⟩ := v d q _ h (pending k)
    have g := Nat.le_trans a (p.mono (Nat.add_le_add_left l d.length))
    have u := Runs.again (t:=Uniform.more 1) rfl (w.seq (resume d q y k)) r
    exact u.moreTime (by rw [Nat.one_mul];omega)
  | @call q y z u f n i l h _ _ left right =>
    obtain ⟨j,w,a⟩ := v d q _ h (pending k)
    have g := Nat.le_trans a (p.mono (Nat.add_le_add_left l d.length))
    have b := left (some (f,pending k)) (right k r)
    have u₁ := Runs.again (t:=Uniform.more 1) rfl (w.seq (descend d q (pending k) u f)) b
    change j+price q (invoke u f)+5*f.length+1 ≤ _ at g
    exact u₁.moreTime (by simp only [debt,Nat.succ_mul,Nat.add_mul];omega)
  | more _ l ih =>
    exact (ih k r).moreTime (Nat.add_le_add_right (Nat.add_le_add_right
      (Nat.mul_le_mul_right _ l) _) _)

def runCode (c : Code) := push 1 true ;; execute c

theorem Eval.total (e : Eval R d B [] y n) (p : Poly t) (v : Implements R c t) :
    Runs (runCode c) (inputs d []) (ended d y) (n*t (d.length+B)+2) := by
  have a : inputs d [] = regs d [] [] [] [] [] [] := by
    funext i
    match i with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 => rfl
    | i+7 => simp [inputs,regs]
  rw [a]
  have w := Runs.push_ok (s:=regs d [] [] [] [] [] []) (i:=1) (w:=[]) rfl true
  rw [regs1] at w
  have j := e.run p v none (s:=ended d y) (m:=1) (.exit rfl)
  exact (w.seq j).moreTime (by have : debt none=0 := rfl;omega)

end Return
end Uniform
