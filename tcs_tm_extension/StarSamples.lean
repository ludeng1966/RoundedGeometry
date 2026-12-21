import StarPoint

/-! Random access to the axis and sample views. The cardinalities and
all indices are binary. Concatenation and Cartesian products do not
materialize the lists used in the geometric specification. -/
namespace Uniform.Reader
open Unified Unified.Rails.Endpoint
variable {X Y α β : Type} {E : Env X} {G : Env Y} {r : Y → X} {u v : X → Word}
variable {m n k i : Nat} {s t w : Word}
open RN
variable {I : X → Input} {d l : X → VecD Rat 3} {φ : X → Rank.Format}
variable {P : X → Point} {H : X → Header} {D : X → Record4}
open Unified.Rails.Endpoint.Upper
variable {V U : X → View Rat} {W : X → View (VecD Rat 3)} {z : X → Rat} {f : X → Nat}

structure Scalar (E : Env X) (V : X → View Rat) : Prop where
  size : Binary E (fun x => (V x).size)
  get : ∀ {Y : Type} {G : Env Y} {r : Y → X} {j : Y → Nat}, Ext E G r → Binary G j →
    (∀ y, j y < (V (r y)).size) → Ratio G (fun y => (V (r y)).fetch (j y))

theorem Scalar.lift (p : Scalar E V) (e : Ext E G r) : Scalar G (fun y => V (r y)) :=
  ⟨p.size.lift e,fun h => p.get (e.join h)⟩

theorem Scalar.cons (p : Scalar E V) (a : Ratio E z) :
    Scalar E (fun x => (V x).cons (z x)) := by
  refine ⟨p.size.add (.const 1),?_⟩
  intro Y G r j e k l
  change ∀ y, j y < (V (r y)).size+1 at l
  apply Ratio.cases (k.same (.const 0))
  · exact (a.lift (e.join (G.restrict _))).eq (by intro y;simp [View.cons,of_decide_eq_true y.property])
  let b := G.restrict (fun y => decide (j y=0)=false)
  apply (p.get (e.join b) ((k.lift b).sub (.const 1)) ?_).eq
  · intro y;simp [View.cons,of_decide_eq_false y.property]
  intro y;have := of_decide_eq_false y.property;have := l y;omega

theorem Scalar.cat (p : Scalar E V) (q : Scalar E U) :
    Scalar E (fun x => (V x).cat (U x)) := by
  refine ⟨p.size.add q.size,?_⟩
  intro Y G r j e k l
  change ∀ y, j y < (V (r y)).size+(U (r y)).size at l
  apply Ratio.cases (k.lt (p.size.lift e))
  · let b := G.restrict (fun y => decide (j y<(V (r y)).size)=true)
    exact (p.get (e.join b) (k.lift b) (fun y => of_decide_eq_true y.property)).eq
      (by intro y;simp [View.cat,of_decide_eq_true y.property])
  let b := G.restrict (fun y => decide (j y<(V (r y)).size)=false)
  apply (q.get (e.join b) ((k.sub (p.size.lift e)).lift b) ?_).eq
  · intro y;simp [View.cat,of_decide_eq_false y.property]
  intro y;have := of_decide_eq_false y.property;have := l y;omega

theorem Scalar.minus (p : Scalar E V) : Scalar E (fun x => (V x).map (· - 1)) :=
  ⟨p.size,fun e k h => (p.get e k h).sub (.const 1)⟩

theorem Scalar.plus (p : Scalar E V) : Scalar E (fun x => (V x).map (· + 1)) :=
  ⟨p.size,fun e k h => (p.get e k h).add (.const 1)⟩

theorem cross_bounds {i n m : Nat} (g : i<n*m) : i/m<n ∧ i%m<m := by
  have c : 0<m := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt g)
  exact ⟨(Nat.div_lt_iff_lt_mul c).mpr g,Nat.mod_lt i c⟩

theorem Scalar.half (p : Scalar E V) :
    Scalar E (fun x => (V x).cross (V x) (fun a b => (a+b)/2)) := by
  refine ⟨p.size.mul p.size,?_⟩
  intro Y G r j e k l
  have u := p.size.lift e
  have a := p.get e (k.div u) (fun y => (cross_bounds (l y)).1)
  have b := p.get e (k.mod u) (fun y => (cross_bounds (l y)).2)
  exact (a.add b).div (.const 2)

theorem Scalar.samples (p : Scalar E V) : Scalar E (fun x => Upper.samples (V x)) :=
  (((p.cat p.minus).cat p.plus).cat p.half).cons (.const 0)

theorem walls {a b : X → Rat} (t : Floating E φ) (x : Ratio E a) (y : Ratio E b) :
    Scalar E (fun z => wallView (φ z) (a z) (b z)) := by
  let first := fun z => Unified.index (φ z) (a z)
  let last := fun z => Unified.index (φ z) (b z)
  have p := t.index x
  have q := t.index y
  let V := fun z => (View.range (last z-first z).toNat).map
    (fun j : Nat => Unified.cut (φ z) (first z+j))
  have v : Scalar E V := by
    refine ⟨(q.sub p).toNat,?_⟩
    intro Y G r j e k l
    apply (t.lift e).cut ((p.lift e).add k.cast)
    intro w
    have h : j w < (last (r w)-first (r w)).toNat := l w
    have f := (extended_spec (φ (r w)) (a (r w))).1
    have g := (extended_spec (φ (r w)) (b (r w))).2.1
    simp only [first,last,index_eq] at h ⊢;omega
  exact (v.cons y).cons x

theorem Known.wall (p : Known E I) (i : Fin 3) :
    Scalar E (fun x => Upper.axis (I x).prog.body i) := walls p.fmt (p.lo i) (p.hi i)

theorem Known.slid (p : Known E I) (i : Fin 3) :
    Scalar E (fun x => Upper.slid (I x).prog.body i) :=
  (p.wall i).minus.cat (p.wall i).plus

theorem Known.localWall (p : Known E I) (q : Coord E d) (i : Fin 3) :
    Scalar E (fun x => Upper.localWall (I x).prog.body (d x) i) :=
  ((p.wall i).cons ((q i).add (.const 1))).cons ((q i).sub (.const 1))

end Uniform.Reader
