import TapeWords

/-! Uniform assembly, bounded predicates and bit lookup.
All quantification in the machine ranges over a constructed unary
bound. Predicates are required only at indices in the specified range. -/
namespace Uniform
open Counting
variable {X Y Z : Type} {μ : X → Nat} {f g h : X → Nat} {m n k i j : Nat}
variable {E : Env X} {G : Env Y} {F : Env Z} {r : Y → X}
variable {u v w : X → Word} {x : X} {s : Bank}
variable {a b : X → Bool}

theorem Bit.not (p : Bit E a) : Bit E (fun x => !a x) :=
  (p.select (.const false) (.const true)).eq (by intro x; cases a x <;> rfl)

theorem Bit.and (p : Bit E a) (q : Bit E b) : Bit E (fun x => a x && b x) :=
  (p.select q (.const false)).eq (by intro x; cases a x <;> rfl)

theorem Bit.or (p : Bit E a) (q : Bit E b) : Bit E (fun x => a x || b x) :=
  (p.select (.const true) q).eq (by intro x; cases a x <;> rfl)

theorem Bit.beq (p : Bit E a) (q : Bit E b) : Bit E (fun x => a x == b x) :=
  (p.select q q.not).eq (by intro x; cases a x <;> cases b x <;> rfl)

theorem Bit.toNat (p : Bit E a) : Num E (fun x => (a x).toNat) :=
  (p.choose (.const 1) (.const 0)).eq (by intro x; cases a x <;> rfl)

theorem Num.le (p : Num E f) (q : Num E g) : Bit E (fun x => decide (f x ≤ g x)) :=
  (p.sub q).zeroTest.eq (by intro x; simp; omega)

theorem Num.lt (p : Num E f) (q : Num E g) : Bit E (fun x => decide (f x < g x)) :=
  (q.le p).not.eq (by intro x; apply Bool.eq_iff_iff.mpr; simp)

theorem Num.same (p : Num E f) (q : Num E g) : Bit E (fun x => decide (f x = g x)) :=
  ((p.le q).and (q.le p)).eq (by intro x; apply Bool.eq_iff_iff.mpr; simp;omega)

theorem Num.min (p : Num E f) (q : Num E g) : Num E (fun x => min (f x) (g x)) :=
  ((p.le q).choose p q).eq (by intro x; simp [Nat.min_def])

theorem Num.max (p : Num E f) (q : Num E g) : Num E (fun x => max (f x) (g x)) :=
  ((p.le q).choose q p).eq (by intro x; simp [Nat.max_def])

theorem Num.poly (p : Num E f) {t : Nat → Nat} (h : Poly t) : Num E (fun x => t (f x)) := by
  induction h with
  | arg => exact p
  | const => exact .const _
  | add _ _ a b => exact a.add b
  | mul _ _ a b => exact a.mul b

theorem Calc.get (p : Calc E u) (q : Num E f) (d : Bool) :
    Bit E (fun x => (u x)[f x]?.getD d) :=
  ((p.drop q).head d).eq (by intro x; simp [List.headD_eq_head?_getD])

theorem Calc.take (p : Calc E u) (q : Num E f) : Calc E (fun x => (u x).take (f x)) := by
  apply Calc.loop (state:=fun x j => (u x).take j) q ((Calc.nil _).eq (by simp)) p.size
    (by intro x j _; simp;omega)
  intro Y G r j e _ d t
  have a := p.lift e
  apply (t.append ((d.lt a.length).ite (a.get d false) (.nil _))).eq
  intro y
  rw [List.take_add_one]
  by_cases b : j y < (u (r y)).length
  · simp [b]
  simp [b]

theorem Bit.loop {v : X → Nat → Bool} (count : Num E f) (start : Bit E (fun x => v x 0))
    (body : ∀ {Y : Type} {G : Env Y} {r : Y → X} {j : Y → Nat},
      Ext E G r → (∀ y, j y < f (r y)) → Num G j →
      Bit G (fun y => v (r y) (j y)) → Bit G (fun y => v (r y) (j y+1))) :
    Bit E (fun x => v x (f x)) :=
  Calc.loop (state:=fun x k => [v x k]) count start (.const 1) (by simp) body

def Each (E : Env X) (f : X → Nat) (p : X → Nat → Bool) :=
  ∀ {Y : Type} {G : Env Y} {r : Y → X} {j : Y → Nat},
    Ext E G r → (∀ y, j y < f (r y)) → Num G j → Bit G (fun y => p (r y) (j y))

variable {p : X → Nat → Bool}

theorem Num.tabulate (count : Num E f) (t : Each E f p) :
    Calc E (fun x => (List.range (f x)).map (p x)) := by
  apply Calc.loop (state:=fun x j => (List.range j).map (p x)) count
    ((Calc.nil _).eq (by simp)) count.size (by intro x j h; simpa)
  intro Y G r j e m l old
  exact (old.append (t e m l)).eq (by intro y; rw [List.range_succ,List.map_append]; rfl)

theorem Num.all (count : Num E f) (t : Each E f p) :
    Bit E (fun x => (List.range (f x)).all (p x)) := by
  apply Bit.loop (v:=fun x j => (List.range j).all (p x)) count (.const true)
  intro Y G r j e m l old
  exact (old.and (t e m l)).eq (by intro y; simp [List.range_succ])

theorem Num.any (count : Num E f) (t : Each E f p) :
    Bit E (fun x => (List.range (f x)).any (p x)) := by
  apply Bit.loop (v:=fun x j => (List.range j).any (p x)) count (.const false)
  intro Y G r j e m l old
  exact (old.or (t e m l)).eq (by intro y; simp [List.range_succ])

theorem Calc.ext (len : Num E (fun x => (u x).length))
    (bit : Each E (fun x => (u x).length) (fun x j => (u x)[j]?.getD false)) : Calc E u := by
  apply (len.tabulate (p:=fun x j => (u x)[j]?.getD false) @bit).eq
  intro x
  apply List.ext_getElem
  · simp
  intro i a b
  simp [List.getElem?_eq_getElem b]

end Uniform
