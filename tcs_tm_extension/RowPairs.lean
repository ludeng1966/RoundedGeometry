import RowFlood
import SliceMeasure

/-! Actual tables of pairs. Closure uses the same list order and the
same flood and leader routines as the geometric source program. -/
namespace Uniform
open Counting
variable {X Y Z : Type} {μ : X → Nat} {f g h : X → Nat} {m n k i j : Nat}
variable {E : Env X} {G : Env Y} {F : Env Z} {r : Y → X}
variable {u v w : X → Word} {x : X} {s : Bank}
variable {a b : X → Bool}
variable {A B : X → Type} {L M : (x : X) → List (A x)} {C : (x : X) → A x → Word}
variable {D : (x : X) → B x → Word} {p : (x : X) → A x → Bool} {z : (x : X) → A x}
open Wiring.Phase.Slices
variable [∀ x, DecidableEq (A x)] {P : (x : X) → List (A x × A x)}
variable {l t : (x : X) → A x} {rel : (x : X) → A x → A x → Bool}

def couples (C : (x : X) → A x → Word) (x : X) (p : A x × A x) := TM.wrap (C x p.1) (C x p.2)

theorem wrap_inj {a b c d : Word} (h : TM.wrap a b=TM.wrap c d) : a=c ∧ b=d := by
  have e := congrArg front h
  simp only [TM.wrap,front_read] at e
  unfold TM.wrap at h
  rw [e] at h
  have u := List.append_cancel_left h
  have m : a=c := by
    calc
      a = (a++b).take a.length := List.take_left.symm
      _ = c := by rw [u,e,List.take_left]
  exact ⟨m,List.append_cancel_left (m ▸ u)⟩

omit [∀ x, DecidableEq (A x)] in
theorem Faithful.couples (c : Faithful C) : Faithful (Uniform.couples C) := by
  intro x u v h
  obtain ⟨e,b⟩ := wrap_inj h
  exact Prod.ext (c x _ _ e) (c x _ _ b)

theorem Roster.link (d : Roster E (couples C) P) (c : Faithful C)
    (a : Calc E (fun x => C x (l x))) (b : Calc E (fun x => C x (t x))) :
    Bit E (fun x => decide ((l x,t x) ∈ P x)) :=
  d.mem (z:=fun x => (l x,t x)) c.couples (TM.wrap_fast a b)

theorem Roster.arc (d : Roster E (couples C) P) (c : Faithful C) :
    PairTest E C (fun x => Wiring.Phase.Slices.arc (P x)) := by
  intro Y G r a b e u v
  have h : Roster G (couples (fun y => C (r y))) (fun y => P (r y)) := d.lift e
  exact ((h.link (l:=a) (t:=b) (c.pre r) u v).or
    (h.link (l:=b) (t:=a) (c.pre r) v u)).eq (by simp [Wiring.Phase.Slices.arc])

omit [∀ x, DecidableEq (A x)] in
theorem Roster.table (d : Roster E C L) (h : PairTest E C rel) :
    Roster E (couples C) (fun x => Wiring.Phase.Slices.table (L x) (rel x)) := by
  apply d.flatMap (T:=fun x a => ((L x).filter (rel x a)).map (fun b => (a,b)))
  intro Y G r a e _ u
  apply ((d.lift e).filter (p:=fun y => rel (r y) (a y)) ?_).map (T:=fun y b => (a y,b))
  · intro Z H i b w _ v; exact TM.wrap_fast (u.lift w) v
  intro Z H i b w _ v
  exact h (a:=fun z => a (i z)) (b:=b) (e.join w) (u.lift w) v

theorem Roster.active (d : Roster E C L) (c : Faithful C) (a : Roster E (couples C) P) :
    Roster E C (fun x => Wiring.Phase.Slices.active (L x) (P x)) := by
  apply d.filter (p:=fun x u => decide ((u,u) ∈ P x))
  intro Y G r u e _ t
  have h : Roster G (couples (fun y => C (r y))) (fun y => P (r y)) := a.lift e
  exact h.link (l:=u) (t:=u) (c.pre r) t t

theorem Roster.saturate (d : Roster E C L) (c : Faithful C) (a : Roster E (couples C) P) :
    Roster E (couples C) (fun x => Wiring.Phase.Slices.saturate (L x) (P x)) := by
  let nodes := fun x => Wiring.Phase.Slices.active (L x) (P x)
  have b : Roster E C nodes := d.active c a
  apply b.table (rel:=fun x u v => decide (v ∈ search (nodes x) (P x) u))
  intro Y G r u v e x y
  have t := (b.lift e).flood (rel:=fun y => Wiring.Phase.Slices.arc (P (r y)))
    ((Roster.nil G (fun y => C (r y))).cons (z:=u) x) (b.lift e).length
    (fun w i j => a.arc c (e.join w) i j)
  exact t.mem (z:=v) (c.pre r) y

theorem leaders_sub {U : Type} [DecidableEq U] (R : List (U × U)) (l : List U) :
    (leaders R l).Sublist l := by
  induction l with
  | nil => exact List.Sublist.refl _
  | cons a l ih =>
    rw [leaders]
    dsimp only
    split
    · exact .cons _ ih
    exact .cons_cons _ ih

theorem Roster.measured (d : Roster E C L) (c : Faithful C) (a : Roster E (couples C) P) :
    Num E (fun x => Wiring.Phase.Slices.measure (P x) (L x)) := by
  apply Roster.length (C:=C) (L:=fun x => leaders (P x) (L x))
  apply d.filterBound (T:=fun x => leaders (P x)) (fun _ => leaders_sub _) (fun _ => rfl)
  intro Y G r z l e _ u b
  have h : Roster G (couples (fun y => C (r y))) (fun y => P (r y)) := a.lift e
  have f : Bit G (fun y => (leaders (P (r y)) (l y)).any fun v => decide ((z y,v) ∈ P (r y))) := by
    apply b.any
    intro Z H i v w _ t
    have g : Roster H (couples (fun k => C (r (i k)))) (fun k => P (r (i k))) := h.lift w
    exact g.link (l:=fun k => z (i k)) (t:=v) ((c.pre r).pre i) (u.lift w) t
  exact (Roster.choose f b (b.cons (z:=z) u)).eq (by intro y;rw [leaders])

end Uniform
