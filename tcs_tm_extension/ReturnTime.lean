import ReturnEval
import GameCharacterization

/-! Translate a derivation bound into actual deterministic multi-tape
steps. The time allowance is external to the machine. The program
halts by itself, including on rejected inputs. -/
namespace Uniform
open Counting
variable {X Y Z : Type} {μ : X → Nat} {f g h : X → Nat} {m n k i j : Nat}
variable {E : Env X} {G : Env Y} {F : Env Z} {r : Y → X}
variable {u v w : X → Word} {x : X} {s : Bank}
variable {a b : X → Bool}
namespace Return
variable {w₀ z u₀ f₀ g₀ h₀ k₀ l₀ : Word}
variable {α : X → Action} {R : Word → Word → Action → Prop} {c : Code} {t : Nat → Nat}

def Halts (p : TM.Program) (w y : Word) (n : Nat) :=
  p.length ≤ (TM.steps p n (TM.initial w [])).1 ∧ TM.answer p n w [] = y

theorem Halts.later {p : TM.Program} {w y : Word} (h : Halts p w y n) (e : n≤m) :
    Halts p w y m := by
  have a := TM.stationary p (TM.initial w []) h.1 e
  simpa only [Halts,TM.answer,TM.result,a] using h

theorem translated {d y : Word} (r : Runs c (inputs d []) (ended d y) n) :
    Halts (TM.compile c.machine) d y (2*n) := by
  have s := (TM.simulate_all c.machine d [] n).1
  rw [r.compile] at s
  constructor
  · rw [s]; simp [TM.compile,Code.machine]
  rw [TM.translate_word,readOut,r.compile]
  rfl

def Timed (d v : X → Word) (n : X → Nat) :=
  ∃ (p : TM.Program) (t : Nat → Nat), Poly t ∧ ∀ x,
    Halts p (d x) (v x) (n x * t (d x).length)

theorem Timed.le (h : Timed u v f) (l : ∀ x, f x ≤ g x) : Timed u v g := by
  obtain ⟨p,t,a,b⟩ := h
  exact ⟨p,t,a,fun x => (b x).later (Nat.mul_le_mul_right _ (l x))⟩

theorem Timed.fixed (h : Timed u v f) {r : Y → X}
    (l : Small (fun y => (u (r y)).length) (fun y => f (r y))) :
    TM.Computes (fun y => u (r y)) (fun y => v (r y)) := by
  obtain ⟨p,t,a,b⟩ := h
  obtain ⟨q,g,l⟩ := l
  exact ⟨p,_,g.mul a,fun y => ((b (r y)).later (Nat.mul_le_mul_right _ (l y))).2⟩

theorem Quick.timed (h : Quick R) (small : Small (fun x => (u x).length) g)
    (ev : ∀ x, Eval R (u x) (g x) [] (v x) (f x)) :
    Timed u v (fun x => f x+1) := by
  obtain ⟨c,t,p,o⟩ := h.compile
  obtain ⟨q,b,l⟩ := small
  refine ⟨TM.compile (runCode c).machine,_,
    (Poly.const 2).mul ((p.comp (Poly.arg.add b)).add (.const 2)),fun x => ?_⟩
  apply (translated ((ev x).total p o)).later
  have a := Nat.mul_le_mul_left (f x) (p.mono (Nat.add_le_add_left (l x) (u x).length))
  dsimp only at a
  rw [← Nat.mul_assoc,Nat.mul_comm (f x+1),Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  rw [Nat.succ_mul,Nat.mul_add]
  omega

end Return
end Uniform
