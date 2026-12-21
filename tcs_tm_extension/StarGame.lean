import StarTuples

/-! Bounded universal scans of implicit sample tuples. A scan body
may itself be a game, as required for interior tests. -/
namespace Uniform.Reader
open Unified Unified.Rails.Endpoint Unified.Rails.Endpoint.Upper RN Game
variable {A B X Y : Type} {s : A → Word} {t : B → Word} {I : A → Input} {r : B → A}
variable {a b : A → VecD Rat 3} {d l : X → VecD Rat 3} {E : Env X}
variable {f g : A → Nat} {V : A → View (VecD Rat 3)} {W : A → View Rat}
variable {p : A → Bool} {P : A → VecD Rat 3 → Bool}

structure Scene (s : A → Word) (I : A → Input) : Prop where
  read : ∀ {X : Type} {E : Env X} {x : X → A}, Calc E (fun y => s (x y)) →
    Known E (fun y => I (x y))

structure PointAt (s : A → Word) (a : A → VecD Rat 3) : Prop where
  read : ∀ {X : Type} {E : Env X} {x : X → A}, Calc E (fun y => s (x y)) →
    Coord E (fun y => a (x y))

theorem Scene.pre (p : Scene s I) (h : Fast t (fun y => s (r y))) :
    Scene t (fun y => I (r y)) := by
  constructor;intro X E x g;exact p.read (x:=fun y => r (x y)) (h (x:=x) g)

theorem PointAt.pre (p : PointAt s a) (h : Fast t (fun y => s (r y))) :
    PointAt t (fun y => a (r y)) := by
  constructor;intro X E x g;exact p.read (x:=fun y => r (x y)) (h (x:=x) g)

theorem Scene.test (p : Scene s I) (h : PointAt s a) :
    Q s (fun z => (I z).prog.body.diagram.test (a z)) := by
  apply Q.base;intro X E x g
  exact (p.read (x:=x) g).test (h.read (x:=x) g)

theorem allAxes {V : A → Fin 3 → Bool} (p : ∀ i, Q s (fun x => V x i)) :
    Q s (fun x => (List.finRange 3).all (V x)) := by
  apply ((p 0).and ((p 1).and (p 2))).eq
  intro x;apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true,List.mem_finRange,true_implies,Bool.and_eq_true]
  exact ⟨fun h => Wiring.Frame.each h.1 h.2.1 h.2.2,fun h => ⟨h 0,h 1,h 2⟩⟩

theorem allTuples (v : ∀ {X : Type} {E : Env X} {x : X → A},
      Calc E (fun y => s (x y)) → Tuple E (fun y => V (x y)))
    (body : ∀ {B : Type} {t : B → Word} {r : B → A} {b : B → VecD Rat 3},
      Fast t (fun z => s (r z)) → PointAt t b → Q t (fun z => P (r z) (b z))) :
    Q s (fun z => every (fun i => P z ((V z).fetch i)) (V z).size) := by
  apply Q.bounded (f:=fun z => (V z).size) (V:=fun z i => P z ((V z).fetch i))
    _ true (fun z => every_iff ..)
  · intro B t r i h a l
    apply body (r:=r) (b:=fun z => (V (r z)).fetch (i z)) @h
    constructor;intro X E x q
    have g := v (x:=fun y => r (x y)) (h (x:=x) q)
    exact g.get (Ext.refl E) (a (x:=x) q) (fun y => l (x y))
  intro X E x h;exact (v (x:=x) h).size

theorem Coord.equal (h : Coord E d) (g : Coord E l) :
    Bit E (fun x => decide (∀ i, d x i=l x i)) := by
  apply (Bit.all3 (a:=fun x i => decide (d x i=l x i)) (fun i => (h i).same (g i))).iff
  intro x;simp

theorem Coord.inTest (h : Coord E d) (g : Coord E l) (q : Bool) :
    Bit E (fun x => inTestD q (d x) 1 (l x)) := by
  cases q
  · apply (Bit.all3 (a:=fun x i => decide (d x i-1<l x i) && decide (l x i<d x i+1))
      (fun i => (((h i).sub (.const 1)).lt (g i)).and ((g i).lt ((h i).add (.const 1))))).iff
    intro x;simp [inTestD]
  apply (Bit.all3 (a:=fun x i => decide (d x i-1≤l x i) && decide (l x i≤d x i+1))
    (fun i => (((h i).sub (.const 1)).le (g i)).and ((g i).le ((h i).add (.const 1))))).iff
  intro x;simp [inTestD]

theorem PointAt.inTest (h : PointAt s a) (g : PointAt s b) (q : Bool) :
    Q s (fun z => inTestD q (a z) 1 (b z)) := by
  apply Q.base;intro X E x t
  exact (h.read (x:=x) t).inTest (g.read (x:=x) t) q

end Uniform.Reader
