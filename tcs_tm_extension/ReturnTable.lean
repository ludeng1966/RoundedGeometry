import ReturnTime
import BitSearch

/-! Prefix dispatch and partial step specifications. A rule only
constrains queries encountered in verified evaluations. -/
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

theorem Written.branch (p : Bit E a)
    (yes : Written (E.whereOn fun x => a x=true) (fun x => α x))
    (no : Written (E.whereOn fun x => a x=false) (fun x => α x)) :
    Written E α :=
  ⟨p.cases yes.call no.call,p.branch yes.target no.target,p.branch yes.frame no.frame⟩

theorem Written.choose {β : X → Action} (p : Bit E a) (y : Written E α) (n : Written E β) :
    Written E (fun x => if a x then α x else β x) :=
  ⟨(p.select y.call n.call).eq (by intro x;split <;> rfl),
   (p.ite y.target n.target).eq (by intro x;split <;> rfl),
   (p.ite y.frame n.frame).eq (by intro x;split <;> rfl)⟩

def family {V : Type} (inp enc : V → Word) (act : V → Action) : Rule :=
  fun d q a => ∃ v, inp v=d ∧ enc v=q ∧ act v=a

theorem family_quick (h : ∀ {X : Type} {E : Env X} {x : X → V},
    Calc E (fun y => inp (x y)) → Calc E (fun y => enc (x y)) →
    Written E (fun y => act (x y))) : Quick (family inp enc act) := by
  intro X E d q a e s t
  let v := fun x => Classical.choose (e x)
  have l x : inp (v x)=d x ∧ enc (v x)=q x ∧ act (v x)=a x := Classical.choose_spec (e x)
  exact (h (x:=v) (s.eq fun x => (l x).1.symm) (t.eq fun x => (l x).2.1.symm)).eq
    (fun x => (l x).2.2)

def pair (s t : Rule) : Rule := fun d q a => if q.headD false then t d q.tail a else s d q.tail a

theorem Quick.pair (p : Quick R₁) (q : Quick R₂) : Quick (Return.pair R₁ R₂) := by
  intro X E d u a e s t
  apply Written.branch (t.head false)
  · let z := E.restrict (fun x => (u x).headD false=true)
    exact q (fun x => by have h := e x;rw [Return.pair,ite_eq_left x.property] at h;exact h)
      (s.lift z) (t.tail.lift z)
  let z := E.restrict (fun x => (u x).headD false=false)
  exact p (fun x => by have h := e x;rw [Return.pair,x.property] at h;exact h)
    (s.lift z) (t.tail.lift z)

def start (first rest : Rule) : Rule :=
  fun d q a => if q.isEmpty then first d q a else rest d q a

theorem Quick.start (p : Quick R₁) (q : Quick R₂) : Quick (Return.start R₁ R₂) := by
  intro X E d u a e s t
  apply Written.branch t.empty
  · let z := E.restrict (fun x => (u x).isEmpty=true)
    exact p (fun x => by have h := e x;rw [Return.start,ite_eq_left x.property] at h;exact h)
      (s.lift z) (t.lift z)
  let z := E.restrict (fun x => (u x).isEmpty=false)
  exact q (fun x => by have h := e x;rw [Return.start,x.property] at h;exact h)
    (s.lift z) (t.lift z)

def impossible : Rule := fun _ _ _ => False

theorem impossible_quick : Quick impossible := by
  intro X E u v a h _ _
  exact (Written.done (Calc.nil E)).eq (fun x => False.elim (h x))

def table : List Rule → Rule
  | [] => impossible
  | p::ps => pair p (table ps)

theorem table_quick (L : List Rule) (h : ∀ p ∈ L, Quick p) : Quick (table L) := by
  induction L with
  | nil => exact impossible_quick
  | cons p L ih =>
    exact Quick.pair (h p (by simp)) (ih (fun r m => h r (by simp [m])))

end Return
end Uniform
