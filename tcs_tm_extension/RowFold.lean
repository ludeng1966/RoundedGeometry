import RowLists

/-! Right-to-left evaluation using the encoded suffix as loop state. -/
namespace Uniform
open Counting
variable {X Y Z : Type} {μ : X → Nat} {f g h : X → Nat} {m n k i j : Nat}
variable {E : Env X} {G : Env Y} {F : Env Z} {r : Y → X}
variable {u v w : X → Word} {x : X} {s : Bank}
variable {a b : X → Bool}
variable {A B : X → Type} {L M : (x : X) → List (A x)} {C : (x : X) → A x → Word}
variable {D : (x : X) → B x → Word} {p : (x : X) → A x → Bool} {z : (x : X) → A x}
variable {U : (x : X) → List (A x) → Word}

theorem Roster.fold (d : Roster E C L) (start : Calc E (fun x => U x []))
    (s : Small E.size g)
    (b : ∀x l,l.Sublist (L x) → (U x l).length ≤ g x)
    (body : ∀ {Y : Type} {G : Env Y} {r : Y → X}
      {z : (y : Y) → A (r y)} {l : (y : Y) → List (A (r y))}, Ext E G r →
      (∀ y, (z y::l y).Sublist (L (r y))) → Calc G (fun y => C (r y) (z y)) →
      Calc G (fun y => U (r y) (l y)) → Calc G (fun y => U (r y) (z y::l y))) :
    Calc E (fun x => U x (L x)) := by
  let T := fun x i => U x ((L x).drop ((L x).length-i))
  apply Calc.eq (u:=fun x => T x (L x).length) _ (by simp [T])
  apply Calc.iterate (state:=T) d.length (start.eq (by simp [T])) s
    (fun x i _ => b x _ (List.drop_sublist ..))
  intro Y G r j e k i prev
  let a := fun y => (L (r y)).length-j y-1
  have t (y : Y) : a y < (L (r y)).length := by have := k y;unfold a;omega
  let z := fun y => (L (r y)).get ⟨a y,t y⟩
  let l := fun y => (L (r y)).drop ((L (r y)).length-j y)
  have eq (y : Y) : (L (r y)).drop (a y)=z y::l y := by
    rw [List.drop_eq_getElem_cons (t y),show a y+1=(L (r y)).length-j y from by
      have := k y;unfold a;omega]
    rfl
  have m (y : Y) : (z y::l y).Sublist (L (r y)) := eq y ▸ List.drop_sublist ..
  apply (body (z:=z) (l:=l) e m ((d.lift e).get i t) prev).eq
  intro y;unfold T
  rw [← eq y,Nat.sub_add_eq]

theorem Roster.filterBound (d : Roster E C L) {T : (x : X) → List (A x) → List (A x)}
    (b : ∀x l,(T x l).Sublist l) (start : ∀x,T x []=[])
    (body : ∀ {Y : Type} {G : Env Y} {r : Y → X}
      {z : (y : Y) → A (r y)} {l : (y : Y) → List (A (r y))}, Ext E G r →
      (∀ y, (z y::l y).Sublist (L (r y))) → Calc G (fun y => C (r y) (z y)) →
      Roster G (fun y => C (r y)) (fun y => T (r y) (l y)) →
      Roster G (fun y => C (r y)) (fun y => T (r y) (z y::l y))) :
    Roster E C (fun x => T x (L x)) := by
  apply d.fold (U:=fun x l => block (C x) (T x l)) ((Calc.nil _).eq (by simp [start]))
    d.data.size (fun x l t => Block.sub _ ((b x l).trans t))
  intro Y G r z l e a p q
  exact body (z:=z) (l:=l) e a p q

theorem Roster.filterSplit {A : Type} (c : A → Word) (l : List A) (p : A → Bool) :
    (block c (l.filter p)).length + (block c (l.filter fun a => !p a)).length =
      (block c l).length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases h : p a <;> simp [List.filter,h,TM.wrap] <;> omega

end Uniform
