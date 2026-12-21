import TapeContext

/-! Primitive word operations, including lazy choice. The two
branches may use assumptions about the value of the test. -/
namespace Uniform
open Counting
variable {X Y Z : Type} {μ : X → Nat} {f g h : X → Nat} {m n k i j : Nat}
variable {E : Env X} {G : Env Y} {F : Env Z} {r : Y → X}
variable {u v w : X → Word} {x : X} {s : Bank}
variable {a b : X → Bool}

def unary (n : Nat) : Word := List.replicate n true
@[simp] theorem unary_len (n : Nat) : (unary n).length=n := List.length_replicate
@[simp] theorem unary_zero : unary 0 = [] := rfl
theorem unary_succ (n : Nat) : unary (n+1) = true::unary n := List.replicate_succ

def Num (E : Env X) (f : X → Nat) := Calc E (fun x => unary (f x))
def Bit (E : Env X) (f : X → Bool) := Calc E (fun x => [f x])

theorem Num.size (t : Num E f) : Small E.size f := by simpa using Calc.size t
theorem Num.eq (t : Num E f) (h : ∀ x, f x=g x) : Num E g := funext h ▸ t
theorem Bit.eq (t : Bit E a) (h : ∀ x, a x=b x) : Bit E b := funext h ▸ t
theorem Num.lift (t : Num E f) (l : Ext E G r) : Num G (fun y => f (r y)) := Calc.lift (u:=fun x => unary (f x)) t l
theorem Bit.lift (t : Bit E a) (l : Ext E G r) : Bit G (fun y => a (r y)) := Calc.lift t l

theorem Calc.nil (E : Env X) : Calc E (fun _ => []) := by
  intro k _
  refine ⟨nop,_,.const 1,fun x s h => ?_⟩
  rw [show set s k [] = s from h.blank k (Nat.le_refl _) ▸ set_self s k]
  exact Runs.nop_ok s

theorem Calc.push (p : Calc E u) (d : Bool) : Calc E (fun x => d::u x) := by
  intro k l
  obtain ⟨c,t,h,r⟩ := p k l
  refine ⟨c ;; Uniform.push k d,_,h.add (.const 1),fun x s hs => ?_⟩
  have z := (r x s hs).seq (Runs.push_ok (at_set ..) d)
  rwa [set_set] at z

theorem Calc.tail (p : Calc E u) : Calc E (fun x => (u x).tail) := by
  intro k l
  obtain ⟨c,t,h,r⟩ := p k l
  refine ⟨c ;; pop k,_,h.add (.const 1),fun x s hs => ?_⟩
  have z := (r x s hs).seq (Runs.pop_ok (at_set ..))
  rwa [set_set] at z

theorem Calc.const (w : Word) : Calc E (fun _ => w) := by
  induction w with
  | nil => exact .nil _
  | cons d w h => exact h.push d

theorem Num.const (n : Nat) : Num E (fun _ => n) := Calc.const _
theorem Bit.const (d : Bool) : Bit E (fun _ => d) := Calc.const _

theorem Calc.test (p : Calc E u) (d : Option Bool → Bool) :
    Bit E (fun x => d (u x).head?) := by
  intro k l
  obtain ⟨c,t,h,r⟩ := p k l
  let act := Code.cond (Test.mk k d) (drain k ;; Uniform.push k true)
    (drain k ;; Uniform.push k false)
  refine ⟨c ;; act,_,h.add ((h.mul (.const 2)).add (.const 3)),fun x s hs => ?_⟩
  have v := r x s hs
  have j := v.length k
  simp only [at_set,hs.blank k (Nat.le_refl _),List.length_nil,Nat.zero_add] at j
  have g (d' : Bool) := (Runs.drain_ok (at_set s k (u x))).seq
    (Runs.push_ok (at_set ..) d')
  have y : Runs act (set s k (u x)) (set s k [d (u x).head?]) ((u x).length*2+1+1+1) := by
    apply Runs.choose
    simp only [Test.on,at_set]
    cases e : d (u x).head? <;> simp only [Bool.false_eq_true,↓reduceIte]
    · simpa only [set_set] using g false
    simpa only [set_set] using g true
  exact v.seq (y.moreTime (by omega))

theorem Calc.head (p : Calc E u) (d : Bool) :
    Bit E (fun x => (u x).headD d) :=
  (p.test (fun o => o.getD d)).eq (by intro x; cases u x <;> rfl)

theorem Calc.empty (p : Calc E u) : Bit E (fun x => (u x).isEmpty) :=
  (p.test Option.isNone).eq (by intro x; cases u x <;> rfl)

def Env.whereOn (E : Env X) (P : X → Prop) : Env {x // P x} :=
  ⟨fun x => E.size x, E.top,fun x => E.bank x⟩

theorem Env.restrict (E : Env X) (P : X → Prop) : Ext E (E.whereOn P) Subtype.val :=
  ⟨Nat.le_refl _,fun _ _ _ => rfl,.base _⟩

theorem Bit.branch (p : Bit E a)
    (yes : Calc (E.whereOn (fun x => a x = true)) (fun x => u x))
    (no : Calc (E.whereOn (fun x => a x = false)) (fun x => u x)) : Calc E u := by
  intro k l
  obtain ⟨c,t,h,r⟩ := p k l
  obtain ⟨f,q,y,w⟩ := yes k l
  obtain ⟨g,m,z,v⟩ := no k l
  refine ⟨c ;; .cond (high k) (pop k ;; f) (pop k ;; g),_,
    h.add (((.const 1 : Poly (fun _ => 1)).add (y.add z)).add (.const 1)),fun x s hs => ?_⟩
  apply (r x s hs).seq
  have e : Runs (pop k) (set s k [a x]) s 1 := by
    have j := Runs.pop_ok (at_set s k [a x])
    rwa [set_set,List.tail_cons,show set s k [] = s from hs.blank k (Nat.le_refl _) ▸ set_self s k] at j
  apply Runs.choose
  simp only [Test.on,high,at_set,List.head?_cons,Option.getD_some]
  cases b : a x <;> rw [b] at e
  · simp only [Bool.false_eq_true,↓reduceIte]
    exact e.seq ((v ⟨x,b⟩ s ⟨hs.read,hs.blank⟩).moreTime (Nat.le_add_left ..))
  simp only [↓reduceIte]
  exact e.seq ((w ⟨x,b⟩ s ⟨hs.read,hs.blank⟩).moreTime (Nat.le_add_right ..))

theorem Bit.ite (p : Bit E a) (q : Calc E u) (r : Calc E v) :
    Calc E (fun x => if a x then u x else v x) := by
  apply p.branch
  · exact (q.lift (E.restrict _)).eq (fun x => (ite_eq_left x.property).symm)
  exact (r.lift (E.restrict _)).eq (fun x => (ite_eq_right (by simp [x.property])).symm)

theorem Bit.select (p : Bit E a) {c : X → Bool} (q : Bit E b) (r : Bit E c) :
    Bit E (fun x => if a x then b x else c x) :=
  (p.ite q r).eq (by intro x; cases b : a x <;> simp [b])

theorem Bit.choose (p : Bit E a) (q : Num E f) (r : Num E g) :
    Num E (fun x => if a x then f x else g x) :=
  (p.ite q r).eq (by intro x; cases b : a x <;> simp [b])

theorem Bit.cons (p : Bit E a) (q : Calc E u) : Calc E (fun x => a x::u x) :=
  (p.ite (q.push true) (q.push false)).eq (by intro x; cases a x <;> rfl)

end Uniform
