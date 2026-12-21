import RowStream

/-! Combinators for polynomial-time processing of coded finite lists. -/
namespace Uniform
open Counting
variable {X Y Z : Type} {μ : X → Nat} {f g h : X → Nat} {m n k i j : Nat}
variable {E : Env X} {G : Env Y} {F : Env Z} {r : Y → X}
variable {u v w : X → Word} {x : X} {s : Bank}
variable {a b : X → Bool}
variable {A B : X → Type} {L M : (x : X) → List (A x)} {C : (x : X) → A x → Word}
variable {D : (x : X) → B x → Word} {p : (x : X) → A x → Bool} {z : (x : X) → A x}

theorem Roster.nil (E : Env X) (C : (x : X) → A x → Word) : Roster E C (fun _ => []) :=
  Calc.nil _

theorem Roster.cons (t : Roster E C L) (a : Calc E (fun x => C x (z x))) :
    Roster E C (fun x => z x :: L x) :=
  (TM.wrap_fast a t.data).eq (fun _ => (Block.cons ..).symm)

theorem Roster.append (a : Roster E C L) (b : Roster E C M) :
    Roster E C (fun x => L x++M x) :=
  (a.data.append b.data).eq (fun _ => (Block.append ..).symm)

theorem Roster.eq (a : Roster E C L) (b : ∀x,L x=M x) : Roster E C M := funext b ▸ a

theorem Roster.choose (t : Bit E a) (p : Roster E C L) (q : Roster E C M) :
    Roster E C (fun x => if a x then L x else M x) :=
  (t.ite p.data q.data).eq (fun x => by dsimp only; split <;> rfl)

theorem Roster.chunks (d : Roster E C L) {F : (x : X) → A x → Word}
    (h : ∀ {Y : Type} {G : Env Y} {r : Y → X} {z : (y : Y) → A (r y)}, Ext E G r →
      (∀ y, z y ∈ L (r y)) → Calc G (fun y => C (r y) (z y)) →
      Calc G (fun y => F (r y) (z y))) :
    Calc E (fun x => (L x).flatMap (F x)) := by
  apply Calc.eq _ (fun x => Block.indexed (L x) (F x))
  apply d.length.chunks
  intro Y G r i e b t
  let z := fun y => (L (r y)).get ⟨i y,b y⟩
  apply (h (z:=z) e (fun y => List.getElem_mem (b y)) ((d.lift e).get t b)).eq
  intro y;dsimp only;rw [dite_eq_left (b y)];rfl

theorem Roster.flatMap (d : Roster E C L) {T : (x : X) → A x → List (B x)}
    (h : ∀ {Y : Type} {G : Env Y} {r : Y → X} {z : (y : Y) → A (r y)}, Ext E G r →
      (∀ y, z y ∈ L (r y)) → Calc G (fun y => C (r y) (z y)) →
      Roster G (fun y => D (r y)) (fun y => T (r y) (z y))) :
    Roster E D (fun x => (L x).flatMap (T x)) :=
  (d.chunks (F:=fun x z => block (D x) (T x z))
    (fun e b a => (h e b a).data)).eq (fun _ => by simp only [block,List.flatMap_assoc])

theorem Roster.map (d : Roster E C L) {T : (x : X) → A x → B x}
    (h : ∀ {Y : Type} {G : Env Y} {r : Y → X} {z : (y : Y) → A (r y)}, Ext E G r →
      (∀ y, z y ∈ L (r y)) → Calc G (fun y => C (r y) (z y)) →
      Calc G (fun y => D (r y) (T (r y) (z y)))) :
    Roster E D (fun x => (L x).map (T x)) :=
  (d.chunks (F:=fun x z => TM.wrap (D x (T x z)) [])
    (fun e b a => TM.wrap_fast (h e b a) (Calc.nil _))).eq
      (fun _ => by simp only [block,List.flatMap_map])

def EachEntry (E : Env X) (C : (x : X) → A x → Word) (L : (x : X) → List (A x))
    (p : (x : X) → A x → Bool) :=
  ∀ {Y : Type} {G : Env Y} {r : Y → X} {z : (y : Y) → A (r y)}, Ext E G r →
    (∀ y, z y ∈ L (r y)) → Calc G (fun y => C (r y) (z y)) →
    Bit G (fun y => p (r y) (z y))

theorem Roster.filter (d : Roster E C L) (h : EachEntry E C L p) :
    Roster E C (fun x => (L x).filter (p x)) := by
  have e (x : X) (l : List (A x)) :
      (l.flatMap fun z => if p x z then [z] else []) = l.filter (p x) := by
    induction l with
    | nil => rfl
    | cons a l ih => cases b : p x a <;> simp [List.filter,b,ih]
  apply Roster.eq (C:=C) _ (fun x => e x (L x))
  apply d.flatMap
  intro Y G r z l b c
  have a := Roster.nil G (fun y => C (r y))
  exact Roster.choose (h (z:=z) l b c) (a.cons (z:=z) c) a

theorem Roster.any (d : Roster E C L) (h : EachEntry E C L p) :
    Bit E (fun x => (L x).any (p x)) := by
  apply (d.filter h).empty.not.eq
  intro x
  generalize L x = l
  induction l with
  | nil => rfl
  | cons a l ih => cases b : p x a <;> simp [List.filter,b,ih]

theorem Roster.all (d : Roster E C L) (h : EachEntry E C L p) :
    Bit E (fun x => (L x).all (p x)) := by
  simp only [List.all_eq_not_any_not]
  exact (d.any (p:=fun x z => !p x z) (fun e b c => (h e b c).not)).not

def Faithful (C : (x : X) → A x → Word) :=
  ∀ x a b, C x a = C x b → a=b

theorem Faithful.pre (c : Faithful C) (r : Y → X) : Faithful (fun y => C (r y)) := fun _ => c _

theorem Roster.mem [∀ x, DecidableEq (A x)] (d : Roster E C L) (c : Faithful C)
    (a : Calc E (fun x => C x (z x))) : Bit E (fun x => decide (z x ∈ L x)) := by
  apply (d.any (p:=fun x u => decide (C x (z x)=C x u)) (fun e _ h => (a.lift e).equal h)).eq
  intro x
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨t,h,b⟩;rw [c x _ _ b];exact h
  exact fun h => ⟨_,h,rfl⟩

end Uniform
