import StarGame

/-! The two oriented face relations and all three local predicates
use the original mesh and the original finite-rank test. -/
namespace Uniform.Reader
open Unified Unified.Rails.Endpoint Unified.Rails.Endpoint.Upper RN Game
variable {A B X Y : Type} {s : A → Word} {t : B → Word} {I : A → Input} {r : B → A}
variable {a b : A → VecD Rat 3} {d l : X → VecD Rat 3} {E : Env X}
variable {f g : A → Nat} {V : A → View (VecD Rat 3)} {W : A → View Rat}
variable {p : A → Bool} {P : A → VecD Rat 3 → Bool}
open Unified.Rails.Endpoint.Classify

def meets (a b z : Rat) := decide ((b≤z → a≤z) ∧ (z≤b → z≤a))

theorem meets_fast {a b z : X → Rat} (p : Ratio E a) (q : Ratio E b) (v : Ratio E z) :
    Bit E (fun x => meets (a x) (b x) (z x)) := by
  apply (((q.le v).not.or (p.le v)).and ((v.le q).not.or (v.le p))).iff
  intro x;simp [meets]

theorem axisScan (v : ∀ {X : Type} {E : Env X} {x : X → A},
      Calc E (fun y => s (x y)) → Scalar E (fun y => W (x y)))
    (p : PointAt s a) (q : PointAt s b) (i : Fin 3) :
    Q s (fun z => every (fun k => meets (a z i) (b z i) ((W z).fetch k)) (W z).size) := by
  apply Q.bounded (f:=fun z => (W z).size) (V:=fun z k => meets (a z i) (b z i) ((W z).fetch k))
    _ true (fun _ => every_iff ..)
  · intro B t r j h c l
    apply Q.base;intro X E x g
    let y := fun z => r (x z)
    have w := h (x:=x) g
    have m := (v (x:=y) w).get (Ext.refl E) (c (x:=x) g) (fun z => l (x z))
    exact meets_fast (p.read (x:=y) w i) (q.read (x:=y) w i) m
  intro X E x h;exact (v (x:=x) h).size

theorem Scene.face (h : Scene s I) (p : PointAt s a) (q : PointAt s b) :
    Q s (fun z => Upper.face (I z).prog.body (a z) (b z)) := by
  apply allAxes (V:=fun z i => every
    (fun k => meets (a z i) (b z i) ((slid (I z).prog.body i).fetch k))
    (slid (I z).prog.body i).size)
  intro i
  apply axisScan (W:=fun z => slid (I z).prog.body i) _ p q i
  intro X E x l;exact (h.read (x:=x) l).slid i

theorem Scene.rawFace (h : Scene s I) (p : PointAt s a) (q : PointAt s b) :
    Q s (fun z => Classify.rawFace (I z).prog.body (a z) (b z)) := by
  apply allAxes (V:=fun z i => every
    (fun k => meets (a z i) (b z i) ((axis (I z).prog.body i).fetch k))
    (axis (I z).prog.body i).size)
  intro i
  apply axisScan (W:=fun z => axis (I z).prog.body i) _ p q i
  intro X E x l;exact (h.read (x:=x) l).wall i

theorem Scene.interior (h : Scene s I) (p : PointAt s a) :
    Q s (fun z => insideCell (I z).prog.body (a z)) := by
  apply allTuples (V:=fun z => rawPoints (I z).prog.body)
    (P:=fun z y => !Classify.rawFace (I z).prog.body (a z) y || (I z).prog.body.diagram.test y)
  · intro X E x l;exact (h.read (x:=x) l).raw
  intro B t r b u v
  have g := h.pre (r:=r) @u
  exact (g.rawFace (p.pre (r:=r) @u) v).not.or (g.test v)

theorem Scene.neighborhood (h : Scene s I) (p : PointAt s a) (closed inner : Bool) :
    Q s (fun z => every (fun i =>
      let y := (cube (I z).prog.body (a z)).fetch i
      !inTestD closed (a z) 1 y ||
        (if inner then insideCell (I z).prog.body y else (I z).prog.body.diagram.test y))
      (cube (I z).prog.body (a z)).size) := by
  apply allTuples (V:=fun z => cube (I z).prog.body (a z))
    (P:=fun z y => !inTestD closed (a z) 1 y ||
      (if inner then insideCell (I z).prog.body y else (I z).prog.body.diagram.test y))
  · intro X E x l;exact (h.read (x:=x) l).cube (p.read (x:=x) l)
  intro B t r b u v
  have g := h.pre (r:=r) @u
  apply ((p.pre (r:=r) @u).inTest v closed).not.or
  cases inner
  · exact g.test v
  exact g.interior v

theorem Scene.side (h : Scene s I) (p : PointAt s a) (q : Bool) :
    Q s (fun z => sideCheck q (I z).prog.body (a z)) :=
  h.neighborhood p q q

theorem Scene.safe (h : Scene s I) (p : PointAt s a) :
    Q s (fun z => Upper.safe (I z).prog.body (a z)) :=
  h.neighborhood p true false

end Uniform.Reader
