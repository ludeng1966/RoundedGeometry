import BitArithmetic

/-! A pair of Euclidean steps cuts the first register at least in half.
An all-zero first register leaves the already computed answer in place. -/
namespace Uniform
open Counting
variable {X Y Z : Type} {μ : X → Nat} {f g h : X → Nat} {m n k i j : Nat}
variable {E : Env X} {G : Env Y} {F : Env Z} {r : Y → X}
variable {u v w : X → Word} {x : X} {s : Bank}
variable {a b : X → Bool}

theorem Binary.pairLoop {v : X → Nat → Nat × Nat} (count : Num E f)
    (a : Binary E (fun x => (v x 0).1)) (b : Binary E (fun x => (v x 0).2))
    (cap : Num E g) (bd : ∀ x j, j≤f x → (v x j).1 < 2^g x ∧ (v x j).2 < 2^g x)
    (body : ∀ {Y : Type} {G : Env Y} {r : Y → X} {j : Y → Nat},
      Ext E G r → (∀ y, j y < f (r y)) → Num G j →
      Binary G (fun y => (v (r y) (j y)).1) → Binary G (fun y => (v (r y) (j y)).2) →
      Binary G (fun y => (v (r y) (j y+1)).1) ∧ Binary G (fun y => (v (r y) (j y+1)).2)) :
    Binary E (fun x => (v x (f x)).1) ∧ Binary E (fun x => (v x (f x)).2) := by
  let L := fun x j => digits (g x) (v x j).1
  let R := fun x j => digits (g x) (v x j).2
  let W := fun x j => TM.wrap (L x j) (R x j)
  have h : Calc E (fun x => W x (f x)) := by
    apply Calc.loop (state:=W) count
      (TM.wrap_fast (a.fixed cap (fun x => (bd x 0 (by omega)).1))
        (b.fixed cap (fun x => (bd x 0 (by omega)).2)))
      (cap.succ.size.add (cap.size.add cap.size)) (by simp [W,TM.wrap,L,R])
    intro Y G r j e t k old
    obtain ⟨l,h⟩ := TM.split_wrap (u:=fun y => L (r y) (j y)) (v:=fun y => R (r y) (j y)) old
    obtain ⟨p,q⟩ := body e t k
      ⟨_,l,fun y => val_digits (bd _ _ (Nat.le_of_lt (t y))).1⟩
      ⟨_,h,fun y => val_digits (bd _ _ (Nat.le_of_lt (t y))).2⟩
    exact TM.wrap_fast (p.fixed (cap.lift e) (fun y => (bd _ _ (t y)).1))
      (q.fixed (cap.lift e) (fun y => (bd _ _ (t y)).2))
  obtain ⟨p,q⟩ := TM.split_wrap (u:=fun x => L x (f x)) (v:=fun x => R x (f x)) h
  exact ⟨⟨_,p,fun x => val_digits (bd x _ (Nat.le_refl _)).1⟩,
    ⟨_,q,fun x => val_digits (bd x _ (Nat.le_refl _)).2⟩⟩

def euclid (a b : Nat) :=
  (if b%a=0 then 0 else a%(b%a),if b%a=0 then a else b%a)

theorem euclid_zero (b : Nat) : euclid 0 b=(0,b) := by
  simp [euclid];omega

theorem euclid_ok (a b : Nat) :
    (euclid a b).1 ≤ a/2 ∧ (euclid a b).2 ≤ max a b ∧
    Nat.gcd (euclid a b).1 (euclid a b).2=Nat.gcd a b := by
  by_cases e : b%a=0
  · rw [Nat.gcd_rec a b];simp [euclid,e];omega
  have p : 0<b%a := by omega
  have l := Nat.mod_le b a
  simp only [euclid,ite_eq_right e]
  refine ⟨?_,by omega,(Nat.gcd_rec (b%a) a).symm.trans (Nat.gcd_rec a b).symm⟩
  by_cases c : a<b%a
  · have : a=0 := by
      by_cases h : a=0
      · exact h
      have := Nat.mod_lt b (by omega : 0<a);omega
    simp [this]
  have := Nat.mod_lt a p
  have z := Nat.mod_le (a-b%a) (b%a)
  rw [← Nat.mod_eq_sub_mod (show a≥b%a by omega)] at z
  omega

def gcdState (a b : Nat) : Nat → Nat × Nat
  | 0 => (a,b)
  | j+1 => euclid (gcdState a b j).1 (gcdState a b j).2

theorem gcd_inv (a b j : Nat) :
    (gcdState a b j).1 ≤ a/2^j ∧ (gcdState a b j).2 ≤ max a b ∧
    Nat.gcd (gcdState a b j).1 (gcdState a b j).2=Nat.gcd a b := by
  induction j with
  | zero => simp [gcdState];omega
  | succ j ih =>
    obtain ⟨p,q,r⟩ := euclid_ok (gcdState a b j).1 (gcdState a b j).2
    have z := Nat.div_le_self a (2^j)
    rw [gcdState,Nat.pow_succ,← Nat.div_div_eq_div_mul]
    exact ⟨by omega,by omega,r.trans ih.2.2⟩

theorem Binary.gcd (p : Binary E f) (q : Binary E g) : Binary E (fun x => Nat.gcd (f x) (g x)) := by
  obtain ⟨l,h,b⟩ := (p.max q).fits
  let v := fun x => gcdState (f x) (g x)
  have bound (x : X) (j : Nat) (_ : j≤l x) : (v x j).1 < 2^l x ∧ (v x j).2 < 2^l x := by
    have := gcd_inv (f x) (g x) j
    have := Nat.div_le_self (f x) (2^j)
    have := b x
    unfold v;omega
  have z : Binary E (fun x => (v x (l x)).2) := by
    refine (Binary.pairLoop (v:=v) h p q h bound ?_).2
    intro Y G r j _ _ _ a c
    have d := c.mod a
    have e := d.same (.const 0)
    exact ⟨(e.bin (.const 0) (a.mod d)).eq (by intro y;simp [v,gcdState,euclid]),
      (e.bin a d).eq (by intro y;simp [v,gcdState,euclid])⟩
  apply z.eq
  intro x
  obtain ⟨a,_,e⟩ := gcd_inv (f x) (g x) (l x)
  have t := b x
  rw [Nat.div_eq_of_lt (show f x<2^l x by omega)] at a
  rw [Nat.eq_zero_of_le_zero a,Nat.gcd_zero_left] at e
  exact e

end Uniform
