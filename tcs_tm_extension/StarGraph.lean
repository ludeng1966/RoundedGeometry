import StarFaces

/-! A common graph for open, closed, and strict tests. Every edge
validates its endpoint indices. Thus an extraneous guessed midpoint
cannot become reachable, even after repeated squaring. -/
namespace Uniform.Reader
open Unified Unified.Rails.Endpoint Unified.Rails.Endpoint.Upper RN Game
variable {A B X Y : Type} {s : A → Word} {t : B → Word} {I : A → Input} {r : B → A}
variable {a b : A → VecD Rat 3} {d l : X → VecD Rat 3} {E : Env X}
variable {f g : A → Nat} {V : A → View (VecD Rat 3)} {W : A → View Rat}
variable {p : A → Bool} {P : A → VecD Rat 3 → Bool}
open Unified.Rails.Endpoint.Classify

abbrev Mode := Option Bool

def localTest : Mode → Program 3 → VecD Rat 3 → Bool
  | none => Upper.safe
  | some q => sideCheck q

def link (q : Mode) (I : Instance) (i j : Nat) :=
  let a := (nodes I).fetch i
  let b := (nodes I).fetch j
  localTest q I.body a && localTest q I.body b &&
    (decide (∀ k, a k=b k) || incidence I.body a b)

def pathTest : Mode → Instance → Nat → Nat → Nat → Bool
  | none => bounded
  | some q => Classify.path q

def fitsIndex (J : Instance) (u v : Word) :=
  decide (val u<(nodes J).size) && decide (val v<(nodes J).size)

def edgeTest (q : Mode) (J : Instance) (u v : Word) :=
  fitsIndex J u v && link q J (val u) (val v)

theorem path_base (q : Mode) (J : Instance) (i j : Nat) :
    pathTest q J 0 i j=link q J i j := by cases q <;> rfl

theorem path_step (q : Mode) (J : Instance) (n i j : Nat) :
    pathTest q J (n+1) i j=true ↔ ∃ k, k<(nodes J).size ∧
      pathTest q J n i k=true ∧ pathTest q J n k j=true := by
  cases q <;> simp only [pathTest,bounded,Classify.path,some_iff,Bool.and_eq_true]

theorem path_reach (q : Mode) (J : Instance) (n m : Nat) (g : (nodes J).size<2^m)
    (u v : Word) :
    reach m n (edgeTest q J) u v=true ↔
      val u<(nodes J).size ∧ val v<(nodes J).size ∧ pathTest q J n (val u) (val v)=true := by
  induction n generalizing u v with
  | zero => simp [reach_zero,edgeTest,fitsIndex,path_base,and_assoc]
  | succ n ih =>
    rw [reach_succ,path_step]
    constructor
    · rintro ⟨w,_,h,k⟩
      obtain ⟨l,x,t⟩ := (ih u w).mp h
      obtain ⟨_,r,d⟩ := (ih w v).mp k
      exact ⟨l,r,_,x,t,d⟩
    rintro ⟨l,r,i,b,k,e⟩
    have a := val_digits (Nat.lt_trans b g)
    exact ⟨digits m i,digits_len ..,(ih ..).mpr (by rw [a];exact ⟨l,b,k⟩),
      (ih ..).mpr (by rw [a];exact ⟨b,r,e⟩)⟩

theorem Scene.localTest (h : Scene s I) (q : Mode) (p : PointAt s a) :
    Q s (fun z => Reader.localTest q (I z).prog.body (a z)) := by
  cases q
  · exact h.safe p
  exact h.side p _

theorem Scene.linked (h : Scene s I) (q : Mode) (p : PointAt s a) (v : PointAt s b) :
    Q s (fun z => Reader.localTest q (I z).prog.body (a z) &&
      Reader.localTest q (I z).prog.body (b z) &&
      (decide (∀ i, a z i=b z i) || incidence (I z).prog.body (a z) (b z))) := by
  apply ((h.localTest q p).and (h.localTest q v)).and
  apply Q.or _ ((h.face p v).or (h.face v p))
  apply Q.base
  intro X E x t;exact (p.read (x:=x) t).equal (v.read (x:=x) t)

theorem Scene.valid {u v : A → Word} (h : Scene s I) (a : Fast s u) (b : Fast s v) :
    Simple s (fun z => fitsIndex (I z).prog (u z) (v z)) := by
  intro X E x t
  have k := (h.read (x:=x) t).nodes.size
  exact ((a (x:=x) t).val.lt k).and ((b (x:=x) t).val.lt k)

theorem Scene.edge {u v : A → Word} (h : Scene s I) (q : Mode) (a : Fast s u) (b : Fast s v) :
    Q s (fun z => edgeTest q (I z).prog (u z) (v z)) := by
  let d := fun z => fitsIndex (I z).prog (u z) (v z)
  let U := {z // d z=true}
  let t := restrict s (fun z => d z=true)
  have e : Fast t (fun y => s y.val) := by intro X E x c;exact c
  have p := h.pre (r:=fun y : U => y.val) @e
  apply Q.guard (p:=d) (p₁:=fun z => link q (I z).prog (val (u z)) (val (v z))) (h.valid @a @b)
  apply p.linked (a:=fun z => (nodes (I z.val).prog).fetch (val (u z.val)))
    (b:=fun z => (nodes (I z.val).prog).fetch (val (v z.val))) q
  · constructor;intro X E x c
    have n := (p.read (x:=x) c).nodes
    apply n.get (Ext.refl E) (a (x:=fun y => (x y).val) c).val
    intro y;exact of_decide_eq_true (Bool.and_eq_true_iff.mp (x y).property).1
  constructor;intro X E x c
  have n := (p.read (x:=x) c).nodes
  apply n.get (Ext.refl E) (b (x:=fun y => (x y).val) c).val
  intro y;exact of_decide_eq_true (Bool.and_eq_true_iff.mp (x y).property).2

end Uniform.Reader
