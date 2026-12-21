import TuringStack

/-! The simulation preserves the output word, not only its length.
Halting instructions are stationary and consume any spare clock. -/
namespace Uniform
open Counting
variable {X Y Z : Type} {μ : X → Nat} {f g h : X → Nat} {m n k i j : Nat}
variable {E : Env X} {G : Env Y} {F : Env Z} {r : Y → X}
variable {u v w : X → Word} {x : X} {s : Bank}
variable {a b : X → Bool}
open Wiring.Rows
variable {A B : Type} {enc : A → Word} {src : B → Word} {r₁ r₂ : A → Nat}
namespace TM
variable {p : Program} {t : Tape} {a : Action} {r₀ : Store} {b : Bool} {prog : Machine}

def Fits (b : Bank) (s : Store) := ∀ i, Represents (b i) (s i)
def Related (c : Conf) (s : State) := s.1 = 2*c.1 ∧ Fits c.2 s.2

theorem Fits.update {b : Bank} {s : Store} {t : Tape} {w : Word} (h : Fits b s)
    (i : Nat) (e : Represents w t) : Fits (set b i w) (change s i t) := by
  intro j
  by_cases l : j=i
  · subst j;simpa [change] using e
  simpa only [change,set,ite_eq_right l] using h j

theorem Fits.same {b : Bank} {s : Store} (h : Fits b s) (i : Nat) (d : Nat) :
    Fits b (change s i ((s i).apply ⟨(s i).read,.stay,d⟩)) := by
  simpa only [set_self] using h.update i ((h i).hold d)

@[simp] theorem change_here (s : Store) (i : Nat) (t : Tape) : change s i t i = t := by simp [change]
@[simp] theorem twice (s : Store) (i : Nat) (t v : Tape) :
    change (change s i t) i v = change s i v := by
  funext k; by_cases e : k=i <;> simp [change,e]

theorem pair {b : Bank} {s : Store} (a : Inst) (h : Fits b s) (i : Nat) :
    Related (a.next b) ((second a).fire ((first i a).fire s).2) := by
  cases a with
  | move op d =>
    cases op with
    | skip => exact ⟨rfl,(h.same 0 (2*i+1)).same 0 _⟩
    | pop j =>
      exact ⟨rfl,(h.update j ((h j).lower (2*i+1))).same j _⟩
    | push j x =>
      constructor
      · rfl
      simp only [Rule.fire,second,first,address,change_here,twice,Inst.next,Move.act]
      exact h.update j ((h j).raise _ _ _)
  | test t u v =>
    have l := h.same t.i (2*i+1)
    constructor
    · simp only [Rule.fire,second,first,address,Inst.next,Test.on]
      rw [(l t.i).read]; rfl
    exact l.same t.i _

theorem simulate {s : State} {c : Conf} (p : Machine) (h : Related c s) :
    Related (Uniform.step p c) (steps (translate 0 p) 2 s) := by
  rcases h with ⟨e,g⟩
  cases l : p[c.1]? with
  | none =>
    have z := List.getElem?_eq_none_iff.mp l
    have m : (translate 0 p)[s.1]?=none := List.getElem?_eq_none (by rw [translate_len,e];omega)
    simpa only [steps,step,m,Uniform.step,l] using (show Related c s from ⟨e,g⟩)
  | some a =>
    obtain ⟨u,v⟩ := instructions l 0
    rw [Nat.zero_add] at u
    have t : ((first c.1 a).fire s.2).1=2*c.1+1 := by
      cases a with
      | move z _ => cases z <;> rfl
      | test => rfl
    simp only [steps,step,e,u,t,v,Uniform.step,l]
    exact pair a g _

def compile (p : Machine) := translate 0 p

theorem simulate_all (p : Machine) (x w : Word) (n : Nat) :
    Related (Uniform.steps p n (0,inputs x w)) (steps (compile p) (2*n) (initial x w)) := by
  induction n with
  | zero => exact ⟨rfl,fun _ => rep_start _⟩
  | succ n ih => rw [Nat.mul_succ];exact simulate p ih

theorem translate_word (p : Machine) (x w : Word) (n : Nat) :
    answer (compile p) (2*n) x w = readOut p n x w :=
  ((simulate_all p x w n).2 2).output

theorem translate_bit (p : Machine) (x w : Word) (n : Nat) :
    accepts (compile p) (2*n) x w = accept p n x w := by
  have a : (result (compile p) (2*n) x w).read = (readOut p n x w).head? :=
    ((simulate_all p x w n).2 2).read
  rw [accepts,a,accept,List.headD_eq_head?_getD]

theorem sharp_of (h : Uniform.Sharp enc r₁) : Sharp enc r₁ := by
  obtain ⟨c,q,t,a,b,h⟩ := h
  refine ⟨compile c,q,_,a,(Poly.const 2).mul b,fun x => ?_⟩
  simp only [paths,translate_bit];exact h x

theorem computes_of {out : A → Word} (h : Uniform.Computes enc out) : Computes enc out := by
  obtain ⟨c,q,b,h⟩ := h
  exact ⟨compile c,_,(Poly.const 2).mul b,fun x => (translate_word ..).trans (h x)⟩

theorem answers_of {d : A → Nat → Nat} (h : Uniform.Answers enc d) : Answers enc d := by
  obtain ⟨c,q,b,h⟩ := h
  exact ⟨compile c,_,(Poly.const 2).mul b,fun x w => (translate_word ..).trans (h x w)⟩

theorem metric_of {c : B → Nat} (h : Uniform.Metric enc src c r₁) : Metric enc src c r₁ := by
  obtain ⟨g,d,p,q,t,k⟩ := h
  exact ⟨g,d,computes_of p,answers_of q,t,k⟩

end TM
end Uniform
