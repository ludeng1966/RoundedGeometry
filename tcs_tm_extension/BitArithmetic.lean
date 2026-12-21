import GameAccess

/-! Arithmetic on binary registers, including long division by a
binary divisor. Iteration counts depend on bit lengths. -/
namespace Uniform
open Counting
variable {X Y Z : Type} {μ : X → Nat} {f g h : X → Nat} {m n k i j : Nat}
variable {E : Env X} {G : Env Y} {F : Env Z} {r : Y → X}
variable {u v w : X → Word} {x : X} {s : Bank}
variable {a b : X → Bool}

theorem Binary.mul (p : Binary E f) (q : Binary E g) : Binary E (fun x => f x*g x) := by
  obtain ⟨u,t,hu⟩ := q
  obtain ⟨l,s,b⟩ := p.fits
  let v := fun x j => f x * val ((u x).take j)
  apply Binary.eq (f:=fun x => v x (u x).length) _ (by intro x;simp [v,hu])
  apply Binary.loop (v:=v) t.length ((Binary.const 0).eq (by simp [v])) (s.add t.length)
  · intro x j _
    have a := Nat.lt_of_le_of_lt (val_take_le (u x) j) (val_bound (u x))
    rw [Nat.pow_add]
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_of_lt (b x)))
      (Nat.mul_lt_mul_of_pos_left a (Nat.two_pow_pos _))
  intro Y G r j e _ k old
  have prod := ((p.lift e).fixed (s.lift e) (fun y => b (r y)))
  have a := (k.replicate false).append prod
  have shift : Binary G (fun y => f (r y)*2^j y) :=
    ⟨_,a,fun y => by simp [val_append,val_zeros,val_digits (b (r y)),Nat.mul_comm]⟩
  apply (old.add (((t.lift e).get k false).bin shift (.const 0))).eq
  intro y
  dsimp only [v]
  rw [val_take,Nat.mul_add]
  cases (u (r y))[j y]?.getD false <;> simp

theorem div_digit (x y k : Nat) :
    (if 0<y ∧ (2*(x/y/2^(k+1))+1)*(y*2^k) ≤ x then 2*(x/y/2^(k+1))+1
      else 2*(x/y/2^(k+1))) = x/y/2^k := by
  by_cases l : 0<y
  · simp only [and_iff_right l,← Nat.le_div_iff_mul_le (Nat.mul_pos l (Nat.two_pow_pos k)),
      ← Nat.div_div_eq_div_mul,Nat.pow_succ]
    split <;> omega
  simp [show y=0 by omega]

theorem Binary.div (p : Binary E f) (q : Binary E g) : Binary E (fun x => f x/g x) := by
  obtain ⟨l,s,b⟩ := p.fits
  let v := fun x j => f x/g x/2^(l x-j)
  have a (x : X) : f x/g x<2^l x := Nat.lt_of_le_of_lt (Nat.div_le_self ..) (b x)
  apply Binary.eq (f:=fun x => v x (l x)) _ (by simp [v])
  apply Binary.loop (v:=v) s ((Binary.const 0).eq (by intro x;simp [v,Nat.div_eq_of_lt (a x)]))
    s (fun x _ _ => Nat.lt_of_le_of_lt (Nat.div_le_self ..) (a x))
  intro Y G r j e d k old
  have mul := (q.lift e).mul (((s.lift e).sub k.succ).twoPow)
  have next := old.double.add (.const 1)
  have test := ((Binary.const 0).lt (q.lift e)).and ((next.mul mul).le (p.lift e))
  apply (test.bin next old.double).eq
  intro y
  dsimp only [v]
  have t := d y
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  rw [show l (r y)-j y=l (r y)-(j y+1)+1 by omega]
  exact div_digit ..

theorem Binary.mod (p : Binary E f) (q : Binary E g) : Binary E (fun x => f x%g x) :=
  (p.sub (q.mul (p.div q))).eq (fun _ => Nat.mod_eq_sub_mul_div.symm)

theorem Binary.max (p : Binary E f) (q : Binary E g) : Binary E (fun x => max (f x) (g x)) :=
  ((p.le q).bin q p).eq (by intro x;simp [Nat.max_def])

theorem Binary.min (p : Binary E f) (q : Binary E g) : Binary E (fun x => min (f x) (g x)) :=
  ((p.le q).bin p q).eq (by intro x;simp [Nat.min_def])

end Uniform
