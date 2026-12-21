import ReturnTable
import TuringTotal

/-! Check an input condition inside the control program. Failing the
check returns a constant before the first recursive call. -/
namespace Uniform
open Counting
variable {X Y Z : Type} {μ : X → Nat} {f g h : X → Nat} {m n k i j : Nat}
variable {E : Env X} {G : Env Y} {F : Env Z} {r : Y → X}
variable {u v w : X → Word} {x : X} {s : Bank}
variable {a b : X → Bool}
namespace Return
variable {w₀ z u₀ f₀ g₀ h₀ k₀ l₀ : Word}
variable {α : X → Action} {R : Word → Word → Action → Prop} {c : Code} {t : Nat → Nat}
variable {R₁ R₂ : Rule} {V : Type} {inp enc : V → Word} {act : V → Action}
variable {accept : Word → Bool} {bad : Word} {d q y : Word} {B : Nat}

def guarded (accept : Word → Bool) (bad : Word) (R : Rule) : Rule :=
  fun d q z => if accept d then R d q z else done bad=z

theorem Quick.guarded (p : Quick R) (s : Fast id (fun w => [accept w])) (bad : Word) :
    Quick (Return.guarded accept bad R) := by
  intro X E d q a h v w
  have b : Bit E (fun x => accept (d x)) := s (x:=d) v
  apply Written.branch b
  · let z := E.restrict (fun x => accept (d x)=true)
    exact p (fun x => by have r := h x;rw [Return.guarded,ite_eq_left x.property] at r;exact r)
      (v.lift z) (w.lift z)
  apply (Written.done (.const bad)).eq
  intro x
  have r := h x
  rw [Return.guarded,x.property] at r
  exact r

theorem Eval.guarded (p : Eval R d B q y n) (s : accept d=true) (bad : Word) :
    Eval (Return.guarded accept bad R) d B q y n := by
  induction p with
  | leaf l v => exact .leaf l (by rw [Return.guarded,ite_eq_left s]; exact v)
  | call l v _ _ a b => exact .call l (by rw [Return.guarded,ite_eq_left s]; exact v) a b
  | more _ l i => exact .more i l

def PolynomialTime (i o : X → Word) :=
  ∃ (p : TM.Program) (t : Nat → Nat), Poly t ∧ ∀ x,
    Halts p (i x) (o x) (t (i x).length)

theorem PolynomialTime.computes (p : PolynomialTime u v) : TM.Computes u v := by
  obtain ⟨a,b,h,r⟩ := p
  exact ⟨a,b,h,fun x => (r x).2⟩

theorem Timed.polynomial (h : Timed u v f) (l : Small (fun x => (u x).length) f) :
    PolynomialTime u v := by
  obtain ⟨p,t,a,b⟩ := h
  obtain ⟨q,g,l⟩ := l
  exact ⟨p,_,g.mul a,fun x => (b x).later (Nat.mul_le_mul_right _ (l x))⟩

theorem Quick.restricted (h : Quick R) (s : Fast id (fun w => [accept w])) (bad : Word)
    (small : Small (fun x => (u x).length) g)
    (ev : ∀ x, Eval R (u x) (g x) [] (v x) (f x)) :
    Timed u (fun x => if accept (u x) then v x else bad)
      (fun x => (if accept (u x) then f x else 1)+1) := by
  refine Quick.timed (R:=Return.guarded accept bad R)
    (Quick.guarded h (accept:=accept) s bad) small
    (f:=fun x => if accept (u x) then f x else 1) (fun x => ?_)
  split
  · exact (ev x).guarded (by assumption) _
  rename_i t
  exact Eval.leaf (Nat.zero_le _) (by rw [Return.guarded,ite_eq_right t])

end Return
end Uniform
