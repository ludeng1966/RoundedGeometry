import StarSamples

/-! Tuple access for the cube oracle, the interior oracle, and the
common graph. Products consume a quotient and a remainder per axis. -/
namespace Uniform.Reader
open Unified Unified.Rails.Endpoint
variable {X Y α β : Type} {E : Env X} {G : Env Y} {r : Y → X} {u v : X → Word}
variable {m n k i : Nat} {s t w : Word}
open RN
variable {I : X → Input} {d l : X → VecD Rat 3} {φ : X → Rank.Format}
variable {P : X → Point} {H : X → Header} {D : X → Record4}
open Unified.Rails.Endpoint.Upper
variable {V U : X → View Rat} {W : X → View (VecD Rat 3)} {z : X → Rat} {f : X → Nat}

structure Tuple (E : Env X) (W : X → View (VecD Rat n)) : Prop where
  size : Binary E (fun x => (W x).size)
  get : ∀ {Y : Type} {G : Env Y} {r : Y → X} {j : Y → Nat}, Ext E G r → Binary G j →
    (∀ y, j y < (W (r y)).size) → ∀ i, Ratio G (fun y => (W (r y)).fetch (j y) i)

theorem tuple {v : X → Fin n → View Rat} (p : ∀ i, Scalar E (fun x => v x i)) :
    Tuple E (fun x => tupleView (v x)) := by
  induction n with
  | zero =>
    refine ⟨.const 1,?_⟩
    intro Y G r j e b h i;exact Fin.elim0 i
  | succ n ih =>
    let tail := fun x => tupleView (n:=n) (fun i => v x i.succ)
    have q : Tuple E tail := ih (v:=fun x i => v x i.succ) (fun i => p i.succ)
    refine ⟨(p 0).size.mul q.size,?_⟩
    intro Y G r j e b h i
    have z := q.size.lift e
    have a := (p 0).get e (b.div z) (fun y => (cross_bounds (h y)).1)
    have t := q.get e (b.mod z) (fun y => (cross_bounds (h y)).2)
    cases i using Fin.cases with
    | zero => exact a
    | succ i => exact t i

theorem Tuple.lift {w : X → View (VecD Rat n)} (p : Tuple E w) (e : Ext E G r) :
    Tuple G (fun y => w (r y)) :=
  ⟨p.size.lift e,fun h => p.get (e.join h)⟩

theorem Tuple.cons (p : Tuple E W) (a : Coord E d) :
    Tuple E (fun x => (W x).cons (d x)) := by
  refine ⟨p.size.add (.const 1),?_⟩
  intro Y G r j e k l i
  change ∀ y, j y < (W (r y)).size+1 at l
  apply Ratio.cases (k.same (.const 0))
  · exact ((a i).lift (e.join (G.restrict _))).eq
      (by intro y;simp [View.cons,of_decide_eq_true y.property])
  let b := G.restrict (fun y => decide (j y=0)=false)
  apply (p.get (e.join b) ((k.lift b).sub (.const 1)) ?_ i).eq
  · intro y;simp [View.cons,of_decide_eq_false y.property]
  intro y;have := of_decide_eq_false y.property;have := l y;omega

theorem Known.cube (p : Known E I) (q : Coord E d) :
    Tuple E (fun x => Upper.cube (I x).prog.body (d x)) :=
  tuple (v:=fun x i => samples (Upper.localWall (I x).prog.body (d x) i))
    (fun i => (p.localWall q i).samples)

theorem Known.raw (p : Known E I) :
    Tuple E (fun x => Classify.rawPoints (I x).prog.body) :=
  tuple (v:=fun x i => samples (Upper.axis (I x).prog.body i)) (fun i => (p.wall i).samples)

theorem Known.nodes (p : Known E I) :
    Tuple E (fun x => Upper.nodes (I x).prog) :=
  ((tuple (v:=fun x i => samples (Upper.slid (I x).prog.body i))
    (fun i => (p.slid i).samples)).cons p.dst).cons p.src

end Uniform.Reader
