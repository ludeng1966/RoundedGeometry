import GameWiring

/-! Uniform access to the normalized formula: both dimensions,
all quantifiers, and all signed literal indices. -/
namespace Uniform.Game
open Counting
variable {A B C X Y Z : Type} {s : A → Word} {t : B → Word} {G : Env X} {H : Env Y}
variable {p p₁ p₂ : A → Bool} {f g : A → Nat}
variable {u v w : Word} {m n i j k : Nat} {a b : Bool}
variable {q q₁ q₂ : A → Word} {V V₁ V₂ : A → Word → Bool}

open Wiring.Rows
variable {F : X → Wiring.Formula} {R : X → CNF} {e : Y → X}

structure Access (G : Env X) (F : X → Wiring.Formula) : Prop where
  depth : Num G (fun x => (F x).n)
  rows : Num G (fun x => (F x).m)
  gate : ∀ {Y : Type} {H : Env Y} {r : Y → X} {j : Y → Nat}, Ext G H r → Num H j →
    Bit H (fun y => (F (r y)).universal (j y))
  get : ∀ {Y : Type} {H : Env Y} {r : Y → X} {c i : Y → Nat}, Ext G H r → Num H c → Num H i →
    (∀ y, c y < (F (r y)).m) → (∀ y, i y<3) →
    Num H (fun y => (F (r y)).variableAt (c y) (i y)) ∧
    Bit H (fun y => (F (r y)).positive (c y) (i y))

theorem Access.lift (d : Access G F) (z : Ext G H e) : Access H (fun y => F (e y)) :=
  ⟨d.depth.lift z,d.rows.lift z,fun h => d.gate (z.join h),fun h => d.get (z.join h)⟩

theorem convert_access {u : X → Word} (a : Calc G u) (f : Uniform.Formula G R) :
    Access G (fun x => convert (u x) (R x)) := by
  have p := a.append ((f.vars.sub a.length).replicate false)
  refine ⟨f.vars.succ,(Num.const 2).mul f.rows,?_,?_⟩
  · intro Y H r j e d
    have v := f.vars.lift e
    exact ((d.lt v).select ((p.lift e).get (v.pred.sub d) true) (.const false)).eq
      (by intro y;simp [convert,padded,expand])
  intro Y H r c i h v t _ l
  have z := f.get h (v.min (f.rows.lift h).pred) t (fun y => index_ok ..) l
  exact ⟨(f.vars.lift h).pred.sub z.1,z.2⟩

def Generated (s : A → Word) (F : A → Wiring.Formula) :=
  ∀ {X : Type} {G : Env X} {x : X → A}, Calc G (fun y => s (x y)) → Access G (fun y => F (x y))

theorem Q.formula (h : Q s p) :
    ∃ F, Generated s F ∧ ∀ a, Wiring.Truth (F a) ↔ p a=true := by
  obtain ⟨q,R,u,v,t⟩ := h.toCNF
  refine ⟨fun a => convert (q a) (R a),?_,?_⟩
  · intro X G x e
    exact convert_access (u (x:=x) e) (read_formula (α:=fun y => R (x y)) (v (x:=x) e))
  intro a;rw [← Wiring.evaluate_iff,convert_eval _ _ (t a).1,(t a).2]

theorem generated {L : Word → Prop} (h : TM.PSpace L) (neg : Bool) :
    ∃ F, Generated id F ∧ ∀ a, Wiring.Truth (F a) ↔ if neg then ¬ L a else L a := by
  obtain ⟨p,g,e⟩ := TM.language_iff.mp h
  cases neg
  · obtain ⟨F,t,k⟩ := g.formula
    exact ⟨F,@t,fun x => (k x).trans (e x).symm⟩
  obtain ⟨F,t,k⟩ := g.not.formula
  exact ⟨F,@t,fun x => by simp [k,e]⟩

end Uniform.Game
