import GameTraverse

/-! The game evaluator is realized by one finite multitape program.
The terminal calculation runs only on length-correct assignments. -/
namespace Uniform

theorem Calc.reverse {X : Type} {G : Env X} {w : X → Word} (d : Calc G w) :
    Calc G (fun x => (w x).reverse) := by
  apply Calc.ext (by simpa using d.length)
  intro Y E r j e b g
  apply ((d.lift e).get (((d.lift e).length.pred).sub g) false).eq
  intro y;dsimp only;rw [List.getElem?_reverse (by simpa using b y)]

end Uniform

namespace Uniform.Game
open Counting
variable {A B C X Y Z : Type} {s : A → Word} {t : B → Word} {G : Env X} {H : Env Y}
variable {p p₁ p₂ : A → Bool} {f g : A → Nat}
variable {u v w : Word} {m n i j k : Nat} {a b : Bool}
variable {q q₁ q₂ : A → Word} {V V₁ V₂ : A → Word → Bool}

variable {c d : X → Cursor} {P L : X → Word} {x : X → A} {z : X → Bool}

theorem enter_fast (p : Calc G P) (l : Calc G L) :
    Calc G (fun x => (enter (P x) (L x)).code) :=
  (((TM.wrap_fast p l).push false).push false).push true

theorem leave_fast (p : Calc G P) (l : Calc G L) (b : Bit G z) :
    Calc G (fun x => (leave (P x) (L x) (z x)).code) :=
  ((b.cons (TM.wrap_fast p l)).push true).push true

theorem back_fast (u : Calc G (fun y => q (x y))) (p : Calc G (fun y => (c y).path))
    (l : Calc G (fun y => (c y).stack)) (b : Bit G (fun y => (c y).bit)) :
    Calc G (fun y => (backtrack (q (x y)) (c y)).code) := by
  have j := (u.get p.tail.length false).select ((l.head false).and b) ((l.head false).or b)
  apply (p.empty.ite (Calc.push b false) ((p.head false).ite (leave_fast p.tail l.tail j)
    (enter_fast (p.tail.push true) (b.cons l)))).eq
  intro y; unfold backtrack;split
  · rfl
  split <;> rfl

theorem forward_fast (h : Matrix s q V) (g : Calc G (fun y => s (x y)))
    (u : Calc G (fun y => q (x y))) (p : Calc G (fun y => (c y).path))
    (l : Calc G (fun y => (c y).stack)) :
    Calc G (fun y => (forward (q (x y)) (V (x y)) (c y)).code) := by
  apply (p.length.same u.length).branch
  · let e := G.restrict (fun y => decide ((c y).path.length=(q (x y)).length)=true)
    have t := h (a:=fun y : {y // decide ((c y).path.length=(q (x y)).length)=true} => x y.val) (g.lift (r:=Subtype.val) e) (p.reverse.lift e)
      (fun y => by simpa using of_decide_eq_true y.property)
    apply (leave_fast (p.lift e) (l.lift e) t).eq
    intro y; simp [forward,of_decide_eq_true y.property]
  apply (enter_fast ((p.lift (G.restrict _)).push false) (l.lift (G.restrict _))).eq
  intro y; simp [forward,of_decide_eq_false y.property]

theorem advance_fast (f : Fast s q) (h : Matrix s q V)
    (r : ∀ y, follows (q (x y)) (V (x y)) (c y) (d y))
    (g : Calc G (fun y => s (x y))) (v : Calc G (fun y => (c y).code)) :
    Calc G (fun y => (d y).code) := by
  have u := f (x:=x) g
  have t : Calc G (fun y => (c y).back::(c y).bit::TM.wrap (c y).path (c y).stack) :=
    v.tail.eq (by intro y;simp [Cursor.code,(r y).1])
  obtain ⟨p,l⟩ := TM.split_wrap (u:=fun y => (c y).path) (v:=fun y => (c y).stack) t.tail.tail
  apply ((t.head false).ite (back_fast (c:=c) (x:=x) u p l (t.tail.head false))
    (forward_fast (c:=c) (x:=x) @h g u p l)).eq
  intro y;rw [← (r y).2.2.2,advance];cases (c y).back <;> simp

theorem Q.space (h : Q s p) : TM.SpaceDecides s p := by
  obtain ⟨q,V,f,g,e⟩ := h
  apply TM.Fixed.space_of
  apply Space.decide (R:=fun a => follows (q a) (V a)) (field:=Cursor.code)
    (init:=enter [] []) (last:=fun a => finish (play (q a) (V a))) rfl
    (by intro a;rw [e];rfl) (fun a => complete ..)
    (((Fast.small (enc:=s) (out:=q) @f).mul (.const 3)).add (.const 4))
  · intro a x y h
    exact ⟨by simp [Cursor.code,h.1],code_size h.2.1,code_size h.2.2.1⟩
  intro Y G x c d h v z
  exact advance_fast (x:=x) (c:=c) (d:=d) @f @g h v z

theorem Q.language {p : Word → Bool} {L : Word → Prop} (h : Q id p)
    (e : ∀ x, L x ↔ p x=true) : TM.PSpace L := ⟨p,h.space,e⟩

end Uniform.Game
