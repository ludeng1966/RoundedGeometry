import BitSigned

/-! Exact rational arithmetic on canonical binary numerators and
denominators. No unit-cost arithmetic on unbounded registers. -/
namespace Uniform
open Counting
variable {X Y Z : Type} {μ : X → Nat} {f g h : X → Nat} {m n k i j : Nat}
variable {E : Env X} {G : Env Y} {F : Env Z} {r : Y → X}
variable {u v w : X → Word} {x : X} {s : Bank}
variable {a b : X → Bool}
variable {z t v : X → Int} {d l : X → Rat}

def Ratio (E : Env X) (d : X → Rat) :=
  Signed E (fun x => (d x).num) ∧ Binary E (fun x => (d x).den)

theorem Ratio.eq (c : Ratio E d) (e : ∀ x, d x=l x) : Ratio E l := funext e ▸ c

theorem Ratio.lift (c : Ratio E d) (e : Ext E G r) : Ratio G (fun y => d (r y)) :=
  ⟨c.1.lift e,c.2.lift e⟩

theorem Ratio.const (a : Rat) : Ratio E (fun _ => a) := ⟨.const _,.const _⟩

theorem Signed.rat (c : Signed E z) : Ratio E (fun x => (z x:Rat)) :=
  ⟨c.eq (by simp),(Binary.const 1).eq (by simp)⟩

theorem Signed.ratio (p : Signed E z) (q : Signed E t) :
    Ratio E (fun x => Rat.divInt (z x) (t x)) := by
  have g := q.gcd p
  exact ⟨((q.sign.mul p).quot g).eq (by intro x;rw [Rat.num_divInt]),
    ((q.same (.const 0)).bin (.const 1) (q.abs.div g)).eq (by intro x;simp [Rat.den_divInt])⟩

theorem Ratio.mul (p : Ratio E d) (q : Ratio E l) : Ratio E (fun x => d x*l x) := by
  apply ((p.1.mul q.1).ratio (p.2.cast.mul q.2.cast)).eq
  intro x;rw [← Rat.divInt_mul_divInt,Rat.num_divInt_den,Rat.num_divInt_den]

theorem Ratio.add (p : Ratio E d) (q : Ratio E l) : Ratio E (fun x => d x+l x) := by
  apply (((p.1.mul q.2.cast).add (q.1.mul p.2.cast)).ratio (p.2.cast.mul q.2.cast)).eq
  intro x;rw [← Rat.divInt_add_divInt _ _ (by simp [Rat.den_nz]) (by simp [Rat.den_nz]),Rat.num_divInt_den,Rat.num_divInt_den]

theorem Ratio.neg (p : Ratio E d) : Ratio E (fun x => -d x) := by
  apply (p.1.neg.ratio p.2.cast).eq
  intro x;rw [← Rat.neg_divInt,Rat.num_divInt_den]

theorem Ratio.sub (p : Ratio E d) (q : Ratio E l) : Ratio E (fun x => d x-l x) :=
  (p.add q.neg).eq (by intro;grind)

theorem Ratio.inv (p : Ratio E d) : Ratio E (fun x => (d x)⁻¹) :=
  (p.2.cast.ratio p.1).eq (by intro;rw [Rat.inv_def])

theorem Ratio.div (p : Ratio E d) (q : Ratio E l) : Ratio E (fun x => d x/l x) :=
  (p.mul q.inv).eq (by intro;rw [Rat.div_def])

theorem Ratio.le (p : Ratio E d) (q : Ratio E l) : Bit E (fun x => decide (d x≤l x)) :=
  ((p.1.mul q.2.cast).le (q.1.mul p.2.cast)).eq
    (by intro;apply Bool.eq_iff_iff.mpr;simp only [decide_eq_true_eq,Rat.le_iff])

theorem Ratio.lt (p : Ratio E d) (q : Ratio E l) : Bit E (fun x => decide (d x<l x)) :=
  ((p.1.mul q.2.cast).lt (q.1.mul p.2.cast)).eq
    (by intro;apply Bool.eq_iff_iff.mpr;simp only [decide_eq_true_eq,Rat.lt_iff])

theorem Ratio.same (p : Ratio E d) (q : Ratio E l) : Bit E (fun x => decide (d x=l x)) :=
  ((p.le q).and (q.le p)).eq (by intro;apply Bool.eq_iff_iff.mpr;simp;grind)

theorem Bit.ratio (p : Bit E a) (c : Ratio E d) (q : Ratio E l) :
    Ratio E (fun x => if a x then d x else l x) :=
  ⟨(p.signed c.1 q.1).eq (by intro;dsimp only;split <;> rfl),
   (p.bin c.2 q.2).eq (by intro;dsimp only;split <;> rfl)⟩

end Uniform
