import BinCells

/-! Arithmetic on variable-width registers, including a loop rule
where the invariant is a bit-length bound on the reachable values. -/
namespace Uniform
open Counting
variable {X Y Z : Type} {μ : X → Nat} {f g h : X → Nat} {m n k i j : Nat}
variable {E : Env X} {G : Env Y} {F : Env Z} {r : Y → X}
variable {u v w : X → Word} {x : X} {s : Bank}
variable {a b : X → Bool}
open Wiring.Rows
variable {A B : Type} {enc : A → Word} {src : B → Word} {r₁ r₂ : A → Nat}
variable {t t₁ t₂ : A → Word → Bool}

theorem Binary.add (p : Binary E f) (q : Binary E g) : Binary E (fun x => f x+g x) := by
  obtain ⟨u,p,d⟩ := p
  obtain ⟨v,q,e⟩ := q
  let k := fun x => max (u x).length (v x).length
  have t := p.scan q (p.length.max q.length) false
  refine ⟨_,t.tail.append (t.head false),fun x => ?_⟩
  change val ((scan false (u x) (v x) (k x)).2++[(scan false (u x) (v x) (k x)).1]) = _
  have z := scan_add (u x) (v x) (k x)
  rw [List.take_of_length_le (Nat.le_max_left ..),List.take_of_length_le (Nat.le_max_right ..),d,e] at z
  simpa only [val_append,val_cons,val_nil,Nat.mul_zero,Nat.add_zero,scan_len] using z

theorem Binary.lt (p : Binary E f) (q : Binary E g) :
    Bit E (fun x => decide (f x < g x)) := by
  obtain ⟨u,p,d⟩ := p
  obtain ⟨v,q,e⟩ := q
  apply ((p.scan q (p.length.max q.length) true).head false).eq
  intro x
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq,← d,← e]
  exact (borrow (s₁:=u x) (s₂:=v x) (Nat.le_max_left ..) (Nat.le_max_right ..)).1

theorem Binary.le (p : Binary E f) (q : Binary E g) :
    Bit E (fun x => decide (f x ≤ g x)) :=
  (q.lt p).not.eq (by intro x;apply Bool.eq_iff_iff.mpr; simp)

theorem Binary.same (p : Binary E f) (q : Binary E g) :
    Bit E (fun x => decide (f x = g x)) :=
  ((p.le q).and (q.le p)).eq (by intro x; apply Bool.eq_iff_iff.mpr; simp;omega)

theorem Binary.sub (p : Binary E f) (q : Binary E g) : Binary E (fun x => f x-g x) := by
  obtain ⟨u,p,d⟩ := p
  obtain ⟨v,q,e⟩ := q
  have s := p.scan q (p.length.max q.length) true
  refine ⟨_,(s.head false).ite (.nil _) s.tail,fun x => ?_⟩
  dsimp only;rw [← d,← e]
  exact (borrow (s₁:=u x) (s₂:=v x) (Nat.le_max_left ..) (Nat.le_max_right ..)).2

theorem Binary.double (p : Binary E f) : Binary E (fun x => 2*f x) := by
  obtain ⟨u,p,e⟩ := p
  exact ⟨_,p.push false,by intro x;simp [e]⟩

theorem Binary.half (p : Binary E f) : Binary E (fun x => f x/2) := by
  obtain ⟨u,p,e⟩ := p
  refine ⟨_,p.tail,fun x => ?_⟩
  dsimp only;rw [← e]; cases u x with
  | nil => rfl
  | cons b w => cases b <;> simp <;> omega

theorem Bit.bin (p : Bit E a) (y : Binary E f) (n : Binary E g) :
    Binary E (fun x => if a x then f x else g x) := by
  obtain ⟨_,s,h⟩ := y
  obtain ⟨_,t,v⟩ := n
  refine ⟨_,p.ite s t,fun x => ?_⟩
  split <;> simp_all

theorem Bit.int (p : Bit E a) : Binary E (fun x => (a x).toNat) :=
  (p.bin (.const 1) (.const 0)).eq (by intro x; cases a x <;> rfl)

theorem Num.twoPow (p : Num E f) : Binary E (fun x => 2^f x) :=
  ⟨_,(p.replicate false).append (.const [true]),by intro x; simp [val_append,val_zeros]⟩

theorem Binary.loop {v : X → Nat → Nat} (count : Num E f) (start : Binary E (fun x => v x 0))
    (cap : Num E h) (bd : ∀ x j, j ≤ f x → v x j < 2^(h x))
    (body : ∀ {Y : Type} {G : Env Y} {r : Y → X} {j : Y → Nat},
      Ext E G r → (∀ y, j y < f (r y)) → Num G j →
      Binary G (fun y => v (r y) (j y)) → Binary G (fun y => v (r y) (j y+1))) :
    Binary E (fun x => v x (f x)) := by
  refine ⟨fun x => digits (h x) (v x (f x)),?_,fun x => val_digits (bd x _ (Nat.le_refl _))⟩
  apply Calc.loop (state:=fun x j => digits (h x) (v x j)) count
    (start.fixed cap (fun x => bd x 0 (Nat.zero_le _))) cap.size (by simp)
  intro Y G r j e l t w
  have a := body e l t ⟨_,w,fun y => val_digits (bd _ _ (Nat.le_of_lt (l y)))⟩
  exact a.fixed (cap.lift e) (fun y => bd _ _ (l y))

theorem Num.binary (p : Num E f) : Binary E f := by
  apply Binary.loop (v:=fun _ j => j) p (.const 0) p
    (fun _ _ h => Nat.lt_of_le_of_lt h Nat.lt_two_pow_self)
  intro Y G r j _ _ _ b
  exact b.add (.const 1)

end Uniform
