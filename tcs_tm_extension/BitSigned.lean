import BitGCD

/-! Signed registers with canonical positive and negative parts. -/
namespace Uniform
open Counting
variable {X Y Z : Type} {μ : X → Nat} {f g h : X → Nat} {m n k i j : Nat}
variable {E : Env X} {G : Env Y} {F : Env Z} {r : Y → X}
variable {u v w : X → Word} {x : X} {s : Bank}
variable {a b : X → Bool}
variable {z t v : X → Int} {d l : X → Rat}

def Signed (E : Env X) (z : X → Int) :=
  Binary E (fun x => (z x).toNat) ∧ Binary E (fun x => (-z x).toNat)

theorem Signed.eq (c : Signed E z) (d : ∀ x, z x = t x) : Signed E t := funext d ▸ c

theorem Signed.lift (c : Signed E z) (e : Ext E G r) : Signed G (fun y => z (r y)) :=
  ⟨c.1.lift e,c.2.lift e⟩

theorem Signed.const (i : Int) : Signed E (fun _ => i) := ⟨.const _,.const _⟩

theorem Binary.cast (c : Binary E f) : Signed E (fun x => (f x:Int)) :=
  ⟨c.eq (by simp),(Binary.const 0).eq (by intro;dsimp only;omega)⟩

theorem Signed.toNat (c : Signed E z) : Binary E (fun x => (z x).toNat) := c.1

theorem Signed.balance (p : Binary E f) (q : Binary E g) (e : ∀ x, (f x:Int)-g x=z x) :
    Signed E z :=
  ⟨(p.sub q).eq (by intro x;have := e x;omega),(q.sub p).eq (by intro x;have := e x;omega)⟩

theorem Signed.abs (c : Signed E z) : Binary E (fun x => (z x).natAbs) :=
  (c.1.add c.2).eq (by intro;omega)

theorem Signed.neg (c : Signed E z) : Signed E (fun x => -z x) :=
  ⟨c.2,c.1.eq (by simp)⟩

theorem Signed.add (c : Signed E z) (p : Signed E t) : Signed E (fun x => z x+t x) :=
  balance (c.1.add p.1) (c.2.add p.2) (by intro;omega)

theorem Signed.sub (c : Signed E z) (p : Signed E t) : Signed E (fun x => z x-t x) :=
  (c.add p.neg).eq (by intro;omega)

theorem Signed.mul (c : Signed E z) (p : Signed E t) : Signed E (fun x => z x*t x) := by
  apply balance ((c.1.mul p.1).add (c.2.mul p.2)) ((c.1.mul p.2).add (c.2.mul p.1))
  intro x
  have d (i : Int) : (i.toNat:Int)-(-i).toNat=i := by omega
  have m : ((z x).toNat - ((-z x).toNat:Int))*((t x).toNat-((-t x).toNat:Int))=z x*t x :=
    by rw [d,d]
  simp only [Int.sub_mul,Int.mul_sub] at m
  simp only [Int.natCast_add,Int.natCast_mul];omega

theorem Signed.lt (c : Signed E z) (p : Signed E t) : Bit E (fun x => decide (z x<t x)) :=
  ((Binary.const 0).lt (p.sub c).1).eq (by intro;apply Bool.eq_iff_iff.mpr;simp <;> omega)

theorem Signed.le (c : Signed E z) (p : Signed E t) : Bit E (fun x => decide (z x≤t x)) :=
  (p.lt c).not.eq (by intro;apply Bool.eq_iff_iff.mpr;simp <;> omega)

theorem Signed.same (c : Signed E z) (p : Signed E t) : Bit E (fun x => decide (z x=t x)) :=
  ((c.le p).and (p.le c)).eq (by intro;apply Bool.eq_iff_iff.mpr;simp <;> omega)

theorem Bit.signed (d : Bit E a) (c : Signed E z) (p : Signed E t) :
    Signed E (fun x => if a x then z x else t x) :=
  ⟨(d.bin c.1 p.1).eq (by intro;dsimp only;split <;> rfl),(d.bin c.2 p.2).eq (by intro;dsimp only;split <;> rfl)⟩

theorem Signed.sign (c : Signed E z) : Signed E (fun x => (z x).sign) := by
  apply ((c.lt (.const 0)).signed (.const (-1))
    (((Signed.const 0).lt c).signed (.const 1) (.const 0))).eq
  intro x
  by_cases h : z x<0
  · simp [h,Int.sign_eq_neg_one_of_neg h]
  by_cases g : 0<z x
  · simp [h,g,Int.sign_eq_one_of_pos g]
  simp [show z x=0 by omega]

theorem Signed.max (c : Signed E z) (p : Signed E t) :
    Signed E (fun x => max (z x) (t x)) :=
  ((c.le p).signed p c).eq (by intro;split <;> simp_all <;> omega)

theorem Signed.min (c : Signed E z) (p : Signed E t) :
    Signed E (fun x => min (z x) (t x)) :=
  ((c.le p).signed c p).eq (by intro;split <;> simp_all <;> omega)

theorem signed_quotient (i : Int) (d : Nat) :
    (if d=0 then 0 else if i<0 then -((((i.natAbs-1)/d:Nat):Int)+1) else ((i.toNat/d:Nat):Int)) =
      i/(d:Int) := by
  by_cases h : d=0
  · simp [h]
  rw [ite_eq_right h]
  cases i with
  | ofNat n => simp [Int.natCast_ediv];omega
  | negSucc n =>
    rw [Int.negSucc_ediv _ (show 0<(d:Int) by omega),ite_eq_left (by omega)]
    simp [Int.natCast_ediv];rfl

theorem Signed.quot (p : Signed E z) (q : Binary E f) : Signed E (fun x => z x/(f x:Int)) := by
  apply ((q.same (.const 0)).signed (.const 0)
    ((p.lt (.const 0)).signed ((((p.abs.sub (.const 1)).div q).cast.add (.const 1)).neg)
      (p.toNat.div q).cast)).eq
  intro x;simp only [decide_eq_true_eq]
  exact signed_quotient ..

theorem Signed.div (p : Signed E z) (q : Signed E t) : Signed E (fun x => z x/t x) := by
  have h := p.quot q.abs
  apply ((q.lt (.const 0)).signed h.neg h).eq
  intro x;simp only [decide_eq_true_eq];split
  · have e : (t x).natAbs=( -t x).toNat := by omega
    rw [e,Int.toNat_of_nonneg (by omega),Int.ediv_neg,Int.neg_neg]
  rw [Int.natAbs_of_nonneg (by omega)]

theorem Signed.mod (p : Signed E z) (q : Signed E t) : Signed E (fun x => z x%t x) :=
  (p.sub (q.mul (p.div q))).eq (fun _ => (Int.emod_def _ _).symm)

theorem Signed.gcd (p : Signed E z) (q : Signed E t) :
    Binary E (fun x => Int.gcd (z x) (t x)) := p.abs.gcd q.abs

end Uniform
