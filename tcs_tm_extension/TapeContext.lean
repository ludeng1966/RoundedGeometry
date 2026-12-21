import TapeMove

/-! Calculation in polynomially many elementary machine moves.
A context fixes the protected input stacks and the length parameter.
Every calculation restores all stacks except its designated output.
The code and its polynomial are independent of the input. -/
namespace Uniform
open Counting
variable {X Y Z : Type} {μ : X → Nat} {f g h : X → Nat} {m n k i j : Nat}

def Small (μ f : X → Nat) := ∃ p, Poly p ∧ ∀ x, f x ≤ p (μ x)

theorem Small.base (μ : X → Nat) : Small μ μ := ⟨_,.arg,fun _ => Nat.le_refl _⟩

theorem Small.const (a : Nat) : Small μ (fun _ => a) := ⟨_,.const a,fun _ => Nat.le_refl _⟩

theorem Small.add (a : Small μ f) (b : Small μ g) : Small μ (fun x => f x+g x) := by
  obtain ⟨_,p,h⟩ := a; obtain ⟨_,q,t⟩ := b
  exact ⟨_,.add p q,fun x => Nat.add_le_add (h x) (t x)⟩

theorem Small.mul (a : Small μ f) (b : Small μ g) : Small μ (fun x => f x*g x) := by
  obtain ⟨_,p,h⟩ := a; obtain ⟨_,q,t⟩ := b
  exact ⟨_,.mul p q,fun x => Nat.mul_le_mul (h x) (t x)⟩

theorem Small.pow (a : Small μ f) (n : Nat) : Small μ (fun x => f x^n) := by
  obtain ⟨_,p,h⟩ := a
  exact ⟨_,p.pow n,fun x => Nat.pow_le_pow_left (h x) n⟩

theorem Small.le (a : Small μ f) (b : ∀ x, g x ≤ f x) : Small μ g := by
  obtain ⟨_,p,h⟩ := a
  exact ⟨_,p,fun x => Nat.le_trans (b x) (h x)⟩

theorem Small.pull {ν : Y → Nat} {r : Y → X} (a : Small μ f)
    (b : Small ν (fun y => μ (r y))) : Small ν (fun y => f (r y)) := by
  obtain ⟨_,p,h⟩ := a; obtain ⟨_,q,t⟩ := b
  exact ⟨_,p.comp q,fun y => Nat.le_trans (h _) (p.mono (t y))⟩

structure Env (X : Type) where
  size : X → Nat
  top : Nat
  bank : X → Bank

variable {E : Env X} {G : Env Y} {F : Env Z} {r : Y → X}
variable {u v w : X → Word} {x : X} {s : Bank}

structure Ready (E : Env X) (k : Nat) (x : X) (s : Bank) : Prop where
  read : ∀ i, i<E.top → s i = E.bank x i
  blank : ∀ i, k≤i → s i = []

theorem Ready.raise (a : Ready E i x s) (b : i ≤ j) : Ready E j x s :=
  ⟨a.read,fun t l => a.blank t (Nat.le_trans b l)⟩

theorem Ready.write (a : Ready E i x s) (b : E.top ≤ i) (w : Word) :
    Ready E (i+1) x (set s i w) :=
  ⟨fun j l => (off_set s w (by omega : j ≠ i)).trans (a.read j l),
   fun j l => (off_set s w (by omega : j ≠ i)).trans (a.blank j (by omega))⟩

structure Ext (E : Env X) (G : Env Y) (r : Y → X) : Prop where
  count : E.top ≤ G.top
  read : ∀ y i, i<E.top → G.bank y i = E.bank (r y) i
  size : Small G.size (fun y => E.size (r y))

theorem Ext.refl (E : Env X) : Ext E E id :=
  ⟨Nat.le_refl _,fun _ _ _ => rfl,.base _⟩

theorem Ext.join {t : Z → Y} (a : Ext E G r) (b : Ext G F t) :
    Ext E F (fun z => r (t z)) :=
  ⟨Nat.le_trans a.count b.count,fun z i l =>
    (b.read z i (Nat.lt_of_lt_of_le l a.count)).trans (a.read _ _ l),a.size.pull b.size⟩

def Calc (E : Env X) (u : X → Word) :=
  ∀ k, E.top≤k → ∃ (p : Code) (t : Nat → Nat), Poly t ∧
    ∀ x s, Ready E k x s → Runs p s (set s k (u x)) (t (E.size x))

theorem Calc.of_cost {p : Nat → Code} {t : X → Nat} (b : Small E.size t)
    (a : ∀ k, E.top ≤ k → ∀ x s, Ready E k x s → Runs (p k) s (set s k (u x)) (t x)) :
    Calc E u := by
  obtain ⟨t,h,r⟩ := b
  exact fun k e => ⟨_,_,h,fun x s g => (a k e x s g).moreTime (r x)⟩

theorem Calc.size (a : Calc E u) : Small E.size (fun x => (u x).length) := by
  obtain ⟨p,t,pt,r⟩ := a E.top (Nat.le_refl _)
  refine ⟨t,pt,fun x => ?_⟩
  let s : Bank := fun i => if i<E.top then E.bank x i else []
  have h : Ready E E.top x s := ⟨fun i l => ite_eq_left l,fun i l => ite_eq_right (by omega)⟩
  have l := (r x s h).length E.top
  simpa only [at_set,h.blank _ (Nat.le_refl _),List.length_nil,Nat.zero_add] using l

theorem Calc.eq (a : Calc E u) (h : ∀ x, u x = v x) : Calc E v := funext h ▸ a

theorem Calc.lift (a : Calc E u) (b : Ext E G r) : Calc G (fun y => u (r y)) := by
  obtain ⟨q,qh,qs⟩ := b.size
  intro k h
  obtain ⟨p,t,tp,run⟩ := a k (Nat.le_trans b.count h)
  refine ⟨p,_,tp.comp qh,fun y s hy => ?_⟩
  exact (run (r y) s ⟨fun i l => (hy.read i (Nat.lt_of_lt_of_le l b.count)).trans
    (b.read y i l),hy.blank⟩).moreTime (tp.mono (qs y))

theorem Calc.input (l : i < E.top) (sz : Small E.size (fun x => (u x).length))
    (h : ∀ x, E.bank x i = u x) : Calc E u := by
  apply Calc.of_cost (p:=fun k => copy i k (k+1)) ((sz.mul (.const 9)).add (.const 2))
  intro k a x s hs
  have v := Runs.copy_ok (by omega : i ≠ k) (by omega : i ≠ k+1) (by omega : k ≠ k+1)
    ((hs.read i l).trans (h x)) (hs.blank k (by omega)) (hs.blank (k+1) (by omega))
  simpa only [List.append_nil] using v

end Uniform
