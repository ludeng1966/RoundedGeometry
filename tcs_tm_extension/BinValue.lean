import CountClosure

/-! Little-endian binary values. Any number of high zeroes may be
present in a work register. A fixed-width encoding and its exact
criterion for lossless trimming are proved separately. -/
namespace Uniform
open Counting
variable {X Y Z : Type} {μ : X → Nat} {f g h : X → Nat} {m n k i j : Nat}
variable {E : Env X} {G : Env Y} {F : Env Z} {r : Y → X}
variable {u v w : X → Word} {x : X} {s : Bank}
variable {a b : X → Bool}
open Wiring.Rows
variable {A B : Type} {enc : A → Word} {src : B → Word} {r₁ r₂ : A → Nat}
variable {t t₁ t₂ : A → Word → Bool}

def val : Word → Nat
  | [] => 0
  | b::w => b.toNat + 2*val w

def digits : Nat → Nat → Word
  | 0,_ => []
  | k+1,x => decide (x%2=1) :: digits k (x/2)

@[simp] theorem val_nil : val []=0 := rfl
@[simp] theorem val_cons (b : Bool) (w : Word) : val (b::w) = b.toNat+2*val w := rfl

theorem val_append (u v : Word) : val (u++v) = val u+2^u.length*val v := by
  induction u with
  | nil => simp
  | cons b u ih =>
    rw [List.cons_append,val_cons,val_cons,ih,List.length_cons,Nat.pow_succ,
      Nat.mul_comm (2^u.length) 2,Nat.mul_assoc]
    omega

theorem val_bound (u : Word) : val u < 2^u.length := by
  induction u with
  | nil => decide
  | cons b u ih =>
    rw [List.length_cons,Nat.pow_succ,val_cons]
    cases b <;> simp <;> omega

@[simp] theorem digits_len (k n : Nat) : (digits k n).length = k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => rw [digits,List.length_cons,ih]

theorem val_digits (h : n < 2^k) : val (digits k n)=n := by
  induction k generalizing n with
  | zero => rw [Nat.pow_zero] at h; simp [digits,show n=0 by omega]
  | succ k ih =>
    rw [Nat.pow_succ] at h
    rw [digits,val_cons,ih (by omega)]
    by_cases e : n%2=1 <;> simp [e] <;> omega

theorem digits_unique {u v : Word} (l : u.length=v.length) (e : val u=val v) : u=v := by
  induction u generalizing v with
  | nil => simpa using l.symm
  | cons b u ih =>
    cases v with
    | nil => simp at l
    | cons c v =>
      simp only [val_cons] at e
      simp only [List.length_cons,Nat.succ.injEq] at l
      cases b <;> cases c <;> simp only [Bool.toNat_true,Bool.toNat_false] at e <;>
        first | omega | rw [ih l (by omega)]

theorem val_take (u : Word) (j : Nat) :
    val (u.take (j+1)) = val (u.take j)+2^j*(u[j]?.getD false).toNat := by
  by_cases e : j<u.length
  · rw [List.take_add_one,val_append,List.length_take_of_le (Nat.le_of_lt e),List.getElem?_eq_getElem e]
    simp
  rw [List.getElem?_eq_none (by omega),List.take_of_length_le (by omega),
    List.take_of_length_le (by omega)]; simp

theorem val_take_le (u : Word) (j : Nat) : val (u.take j) ≤ val u := by
  have t := val_append (u.take j) (u.drop j)
  rw [List.take_append_drop] at t;omega

theorem val_zeros (n : Nat) : val (List.replicate n false) = 0 := by
  induction n with
  | zero => rfl
  | succ n h => simp [List.replicate_succ,h]

theorem fill (u : Word) (k : Nat) (h : val u<2^k) :
    digits k (val u) = (u.take k) ++ List.replicate (k-u.length) false := by
  apply digits_unique
  · simp;omega
  rw [val_digits h,val_append,val_zeros,Nat.mul_zero,Nat.add_zero]
  by_cases e : u.length ≤ k
  · rw [List.take_of_length_le e]
  have a := val_append (u.take k) (u.drop k)
  rw [List.take_append_drop,List.length_take_of_le (by omega)] at a
  by_cases g : val (u.drop k)=0
  · rw [g,Nat.mul_zero] at a; omega
  have := Nat.le_mul_of_pos_right (2^k) (by omega : 0 < val (u.drop k))
  omega

def Binary (E : Env X) (f : X → Nat) :=
  ∃ w, Calc E w ∧ ∀ x, val (w x)=f x

theorem Calc.val (p : Calc E u) : Binary E (fun x => Uniform.val (u x)) :=
  ⟨u,p,fun _ => rfl⟩

theorem Binary.eq (a : Binary E f) (b : ∀ x, f x=g x) : Binary E g := funext b ▸ a

theorem Binary.lift (a : Binary E f) (e : Ext E G r) : Binary G (fun y => f (r y)) := by
  obtain ⟨w,p,b⟩ := a
  exact ⟨_,p.lift e,fun y => b (r y)⟩

theorem Binary.const (n : Nat) : Binary E (fun _ => n) :=
  ⟨_,Calc.const (digits n n),fun _ => val_digits (Nat.lt_two_pow_self)⟩

theorem Num.replicate (a : Num E f) (b : Bool) : Calc E (fun x => List.replicate (f x) b) := by
  apply (a.tabulate (p:=fun _ _ => b) (fun _ _ _ => .const _)).eq
  intro x
  apply List.ext_getElem
  · simp
  intro i l h; simp

theorem Binary.fixed (p : Binary E f) (n : Num E g) (b : ∀ x, f x<2^(g x)) :
    Calc E (fun x => digits (g x) (f x)) := by
  obtain ⟨u,q,e⟩ := p
  apply ((q.take n).append ((n.sub q.length).replicate false)).eq
  intro x
  rw [← e,fill _ _ (by rw [e]; exact b _)]

theorem Binary.fits (p : Binary E f) : ∃ g, Num E g ∧ ∀ x, f x<2^(g x) := by
  obtain ⟨u,q,e⟩ := p
  exact ⟨_,q.length,fun x => by rw [← e];exact val_bound _⟩

end Uniform
