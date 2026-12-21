import ReturnControl
import TapeBasics

/-! The local step is specified by a relation. The same compiled
program must realize every specified step from its two input words,
even when the rest of the stack has arbitrary size. -/
namespace Uniform
open Counting
variable {X Y Z : Type} {μ : X → Nat} {f g h : X → Nat} {m n k i j : Nat}
variable {E : Env X} {G : Env Y} {F : Env Z} {r : Y → X}
variable {u v w : X → Word} {x : X} {s : Bank}
variable {a b : X → Bool}
namespace Return
variable {w₀ z u₀ f₀ g₀ h₀ k₀ l₀ : Word}
variable {α : X → Action} {R : Word → Word → Action → Prop} {c : Code} {t : Nat → Nat}

abbrev Rule := Word → Word → Action → Prop

structure Written (E : Env X) (α : X → Action) : Prop where
  call : Bit E (fun x => (α x).call)
  target : Calc E (fun x => (α x).target)
  frame : Calc E (fun x => (α x).frame)

theorem Written.done (a : Calc E v) : Written E (fun x => Return.done (v x)) :=
  ⟨.const false,a,Calc.nil _⟩

theorem Written.invoke (a : Calc E v) (b : Calc E w) :
    Written E (fun x => Return.invoke (v x) (w x)) :=
  ⟨.const true,a,b⟩

theorem Written.eq {β : X → Action} (a : Written E α) (b : ∀x, α x=β x) : Written E β :=
  funext b ▸ a

def Quick (R : Rule) := ∀ {X : Type} {E : Env X} {d q : X → Word} {α : X → Action},
  (∀x,R (d x) (q x) (α x)) → Calc E d → Calc E q → Written E α

structure Request (R : Rule) where
  data : Word
  query : Word
  action : Action
  allowed : R data query action

def localEnv (R : Rule) : Env (Request R) where
  size x := x.data.length + x.query.length
  top := 3
  bank x := fresh x.data x.query []

theorem local_ready (x : Request R) (l : Word) :
    Ready (localEnv R) 4 x (fresh x.data x.query l) := by
  constructor
  · intro i h
    change i<3 at h
    match i with
    | 0 | 1 | 2 => rfl
    | _+3 => omega
  intro i h
  match i with
  | 0 | 1 | 2 | 3 => omega
  | 4 | 5 | 6 | _+7 => rfl

def Implements (R : Rule) (c : Code) (t : Nat → Nat) :=
  ∀ d q a, R d q a → ∀ l, ∃ n,
    Runs c (fresh d q l) (ready d q l a) n ∧
    n + price q a + 5*a.frame.length + 1 ≤ t (d.length+q.length)

theorem Quick.compile (h : Quick R) : ∃ c t, Poly t ∧ Implements R c t := by
  let E := localEnv R
  have data : Calc E Request.data :=
    Calc.input (i:=0) (by simp [E,localEnv]) ((Small.base E.size).le fun x => Nat.le_add_right ..)
      (fun _ => rfl)
  have query : Calc E Request.query :=
    Calc.input (i:=2) (by simp [E,localEnv]) ((Small.base E.size).le fun x => Nat.le_add_left ..)
      (fun _ => rfl)
  have a : Written E Request.action := h (fun x => x.allowed) data query
  obtain ⟨p,tp,ap,rp⟩ := a.frame 4 (by simp [E,localEnv])
  obtain ⟨q,tq,aq,rq⟩ := a.target 5 (by simp [E,localEnv])
  obtain ⟨r,tr,ar,rr⟩ := a.call 6 (by simp [E,localEnv])
  have cost : Small E.size (fun x =>
      tp (E.size x)+(tq (E.size x)+tr (E.size x)) + price x.query x.action +
      5*x.action.frame.length + 1) := by
    have fixed (v : Nat → Nat) (p : Poly v) : Small E.size (fun x => v (E.size x)) :=
      ⟨v,p,fun _ => Nat.le_refl _⟩
    exact ((((fixed _ ap).add ((fixed _ aq).add (fixed _ ar))).add
      ((((query.size.mul (.const 2)).add (a.target.size.mul (.const 8))).add
        (a.frame.size.mul (.const 6))).add (.const 12))).add
          ((Small.const 5).mul a.frame.size)).add (.const 1)
  obtain ⟨t,b,u⟩ := cost
  refine ⟨p ;; q ;; r,t,b,fun d v z e l => ?_⟩
  let x : Request R := ⟨d,v,z,e⟩
  have f := local_ready x l
  have z₁ := f.write (by simp [localEnv]) x.action.frame
  have z₂ := z₁.write (by simp [localEnv]) x.action.target
  have j := (rp x _ f).seq ((rq x _ z₁).seq (rr x _ z₂))
  simp only [fresh,regs4,regs5,regs6] at j
  exact ⟨_,j,u x⟩

end Return
end Uniform
