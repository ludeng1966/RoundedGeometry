import RowFold
import RN32Proof.Flood

/-! Bounded search on materialized lists. Splitting the unexplored
list preserves the total number of encoded cells. -/
namespace Uniform
open Counting
variable {X Y Z : Type} {μ : X → Nat} {f g h : X → Nat} {m n k i j : Nat}
variable {E : Env X} {G : Env Y} {F : Env Z} {r : Y → X}
variable {u v w : X → Word} {x : X} {s : Bank}
variable {a b : X → Bool}
variable {A B : X → Type} {L M : (x : X) → List (A x)} {C : (x : X) → A x → Word}
variable {D : (x : X) → B x → Word} {p : (x : X) → A x → Bool} {z : (x : X) → A x}
open RN.Flood

namespace Flood
variable {U : Type} {c : U → Word}

def advance (p : U → U → Bool) (t : List U × List U) :=
  let f := neighbour p t.1
  (t.2.filter f ++ t.1,t.2.filter (fun u => !f u))

def grow (p : U → U → Bool) (s : List U × List U) : Nat → List U × List U
  | 0 => s
  | n+1 => advance p (grow p s n)

theorem shift (p : U → U → Bool) (t : List U × List U) (n : Nat) :
    grow p t (n+1)=grow p (advance p t) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [grow,ih];rfl

theorem visit_read (p : U → U → Bool) (t : List U × List U) (n : Nat) :
    (grow p t n).1=visit p n t.1 t.2 := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    rw [shift,visit]
    dsimp only
    split
    · rename_i h
      have e := List.isEmpty_iff.mp h
      have all (x : U) (m : x ∈ t.2) : (!neighbour p t.1 x)=true := by
        by_cases g : neighbour p t.1 x
        · have u : x ∈ t.2.filter (neighbour p t.1) := List.mem_filter.mpr ⟨m,g⟩
          rw [e] at u; contradiction
        simp [g]
      have a : advance p t=t := by
        simp [advance,e,List.filter_eq_self.mpr all]
      have fix (i : Nat) : grow p t i=t := by
        induction i <;> simp [grow, *]
      rw [a,fix]
    exact ih _

def width (c : U → Word) (s : List U × List U) :=
  (block c s.1).length+(block c s.2).length

def store (c : U → Word) (s : List U × List U) :=
  TM.wrap (block c s.1) (block c s.2)

theorem conserved (p : U → U → Bool) (s : List U × List U) (n : Nat) :
    width c (grow p s n)=width c s := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [grow,← ih]
    generalize grow p s n = t
    have h := Roster.filterSplit c t.2 (neighbour p t.1)
    simp only [width,advance,Block.append,List.length_append]
    omega

theorem bound (p : U → U → Bool) (s : List U × List U) (n : Nat) :
    (store c (grow p s n)).length≤2*width c s+1 := by
  rw [← conserved (c:=c) p s n]
  simp [store,TM.wrap,width]
  omega

end Flood

def PairTest (E : Env X) (C : (x : X) → A x → Word) (rel : (x : X) → A x → A x → Bool) :=
  ∀ {Y : Type} {G : Env Y} {r : Y → X} {a b : (y : Y) → A (r y)}, Ext E G r →
    Calc G (fun y => C (r y) (a y)) → Calc G (fun y => C (r y) (b y)) →
    Bit G (fun y => rel (r y) (a y) (b y))

theorem Roster.flood (d : Roster E C L) (s : Roster E C M) (n : Num E f)
    {rel : (x : X) → A x → A x → Bool} (h : PairTest E C rel) :
    Roster E C (fun x => visit (rel x) (f x) (M x) (L x)) := by
  let t := fun x i => Flood.grow (rel x) (M x,L x) i
  have a : Calc E (fun x => Flood.store (C x) (t x (f x))) := by
    apply Calc.loop (state:=fun x j => Flood.store (C x) (t x j)) n
      (TM.wrap_fast s.data d.data)
      (((Small.const 2).mul (s.data.size.add d.data.size)).add (.const 1))
      (fun x j _ => Flood.bound ..)
    intro Y G r j e _ _ prev
    let c := fun y => C (r y)
    let u := fun y => (t (r y) (j y)).1
    let v := fun y => (t (r y) (j y)).2
    obtain ⟨a,b⟩ := TM.split_wrap (u:=fun y => block (c y) (u y))
      (v:=fun y => block (c y) (v y)) prev
    have seen : Roster G c u := a
    have todo : Roster G c v := b
    have q : EachEntry G c v (fun y => neighbour (rel (r y)) (u y)) := by
      intro Z H i z w _ x
      apply (seen.lift w).any
      intro D T k l d _ b
      exact h (a:=l) (b:=fun t => z (k t)) ((e.join w).join d) b (x.lift d)
    exact TM.wrap_fast ((todo.filter q).append seen).data
      (todo.filter (p:=fun y z => !neighbour (rel (r y)) (u y) z)
        (fun e b x => (q e b x).not)).data
  have b := (TM.split_wrap (u:=fun x => block (C x) (t x (f x)).1)
    (v:=fun x => block (C x) (t x (f x)).2) a).1
  exact b.eq (fun x => by rw [show (t x (f x)).1 = _ from Flood.visit_read (rel x) (M x,L x) (f x)])

end Uniform
