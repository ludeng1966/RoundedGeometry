import SpoolPrint

/-! A trace carries the tape contents before and after execution. The
ordinary continuation still only receives the short local value y. -/
namespace Uniform
open Counting
variable {X Y Z : Type} {μ : X → Nat} {f g h : X → Nat} {m n k i j : Nat}
variable {E : Env X} {G : Env Y} {F : Env Z} {r : Y → X}
variable {u v w : X → Word} {x : X} {s : Bank}
variable {a b : X → Bool}
open Return
namespace Spool
variable {q y d z l v₀ v₁ v₂ v₃ : Word} {R P : Return.Rule} {α : X → Action}
variable {c h₀ : Code} {t t₀ : Nat → Nat} {B : Nat}

inductive Trace (R P : Return.Rule) (d : Word) (B : Nat) :
    Word → Word → Word → Word → Nat → Prop where
  | leaf {q y v z : Word} : q.length ≤ B → R d q (done y) → P d q (done z) →
      Trace R P d B q y v (v++z) 1
  | call {q y w u f v v' v'' z : Word} {n m : Nat} :
      q.length ≤ B → R d q (invoke u f) → P d q (done z) →
      Trace R P d B u y (v++z) v' n → Trace R P d B (f++y) w v' v'' m →
      Trace R P d B q w v v'' (n+m+1)
  | more {q y v v' : Word} {n m : Nat} :
      Trace R P d B q y v v' n → n ≤ m → Trace R P d B q y v v' m

def nilRule : Return.Rule := fun _ _ a => a=done []

theorem nil_quick : Quick nilRule := by
  intro X E d q a h _ _
  exact (Written.done (Calc.nil E)).eq (fun x => Eq.symm (h x))

theorem quiet (h : Eval R d B q y n) (v : Word) : Trace R nilRule d B q y v v n := by
  induction h with
  | leaf b h =>
    simpa using Trace.leaf (v:=v) b h (show nilRule _ _ (done []) from rfl)
  | call b h _ _ l r =>
    exact .call b h (z:=[]) rfl (by simpa using l) r
  | more _ b ih => exact ih.more b

def procedure (k : Nat) (c h₀ : Code) := append k h₀ ;; c
def charge (t t₀ : Nat → Nat) (j : Nat) := t j + t₀ j

theorem produces (a : c.bound≤k) (b : h₀.bound≤k) (m : 7≤k)
    (ic : Implements R c t) (ih : Implements P h₀ t₀)
    {α : Action} (v : R d q α) (p : P d q (done z)) (l w : Word) :
    ∃ n, Runs (procedure k c h₀) (put k w (fresh d q l)) (put k (w++z) (ready d q l α)) n ∧
       n+price q α+5*α.frame.length+1 ≤ charge t t₀ (d.length+q.length) := by
  obtain ⟨n,r,h⟩ := ic d q _ v l
  obtain ⟨j,s,e⟩ := ih d q _ p l
  refine ⟨_,(append_ok b m s w).seq (r.frame a (w++z).reverse),?_⟩
  have g : j + (1+(z.length*4+1)) ≤ t₀ (d.length+q.length) := by
    simp only [price,done] at e;omega
  unfold charge;omega

structure Far (k : Nat) (c h₀ : Code) : Prop where
  start : 7 ≤ k
  step : c.bound ≤ k
  emit : h₀.bound ≤ k
  ctl : dispatch.bound ≤ k

def outside (c h₀ : Code) := 7+c.bound+h₀.bound+dispatch.bound

theorem far (c h₀ : Code) : Far (outside c h₀) c h₀ := by
  constructor <;> unfold outside <;> omega

theorem Trace.run (e : Trace R P d B q y v₀ v₁ n) (g : Far k c h₀)
    (p : Poly (charge t t₀)) (ic : Implements R c t) (ih : Implements P h₀ t₀)
    (ctx : Context) {s : Bank} {m : Nat}
    (r : Runs (execute (procedure k c h₀)) (put k v₁ (after d y ctx)) s m) :
    Runs (execute (procedure k c h₀)) (put k v₀ (fresh d q (pending ctx))) s
      (n*charge t t₀ (d.length+B)+debt ctx+m) := by
  have l : 1≠k := by have := g.start;omega
  induction e generalizing ctx m with
  | @leaf q y v z b h a =>
    obtain ⟨j,w,e⟩ := produces g.step g.emit g.start ic ih h a (pending ctx) v
    have b₁ := Nat.le_trans e (p.mono (Nat.add_le_add_left b d.length))
    have z₁ := (resume d q y ctx).frame g.ctl (v++z).reverse
    have u := Runs.again (t:=Uniform.more 1) (by simp only [Test.on,Uniform.more,put,off_set _ _ l];rfl)
      (w.seq z₁) r
    exact u.moreTime (by rw [Nat.one_mul];omega)
  | @call q y w u f v v' v'' z n i b h a _ _ left right =>
    obtain ⟨j,x,e⟩ := produces g.step g.emit g.start ic ih h a (pending ctx) v
    have b₁ := Nat.le_trans e (p.mono (Nat.add_le_add_left b d.length))
    have z₁ := (descend d q (pending ctx) u f).frame g.ctl (v++z).reverse
    have t₁ := left (some (f,pending ctx)) (right ctx r)
    have u₁ := Runs.again (t:=Uniform.more 1) (by simp only [Test.on,Uniform.more,put,off_set _ _ l];rfl)
      (x.seq z₁) t₁
    change j+price q (invoke u f)+5*f.length+1 ≤ _ at b₁
    exact u₁.moreTime (by simp only [debt,Nat.succ_mul,Nat.add_mul];omega)
  | more _ l ih =>
    exact (ih ctx r).moreTime (Nat.add_le_add_right (Nat.add_le_add_right
      (Nat.mul_le_mul_right _ l) _) _)

end Spool
end Uniform
