import BitRatio

/-! Recover a bounded integer from comparison queries to a monotone
threshold. Out-of-range candidates do not call the comparison routine. -/
namespace Uniform
open Counting
variable {X Y Z : Type} {μ : X → Nat} {f g h : X → Nat} {m n k i j : Nat}
variable {E : Env X} {G : Env Y} {F : Env Z} {r : Y → X}
variable {u v w : X → Word} {x : X} {s : Bank}
variable {a b : X → Bool}
variable {z t v : X → Int} {d l : X → Rat}

theorem Bit.cases (t : Bit E a)
    (yes : Bit (E.whereOn (fun x => a x=true)) (fun x => b x))
    (no : Bit (E.whereOn (fun x => a x=false)) (fun x => b x)) : Bit E b :=
  t.branch yes no

theorem Num.cases (t : Bit E a)
    (yes : Num (E.whereOn (fun x => a x=true)) (fun x => f x))
    (no : Num (E.whereOn (fun x => a x=false)) (fun x => f x)) : Num E f :=
  t.branch yes no

theorem Binary.cases (t : Bit E a)
    (yes : Binary (E.whereOn (fun x => a x=true)) (fun x => f x))
    (no : Binary (E.whereOn (fun x => a x=false)) (fun x => f x)) : Binary E f :=
  ⟨fun x => binary (f x),t.branch yes.write no.write,fun _ => binary_ok _⟩

theorem Signed.cases (t : Bit E a)
    (yes : Signed (E.whereOn (fun x => a x=true)) (fun x => z x))
    (no : Signed (E.whereOn (fun x => a x=false)) (fun x => z x)) : Signed E z :=
  ⟨Binary.cases t yes.1 no.1,Binary.cases t yes.2 no.2⟩

theorem Ratio.cases (t : Bit E a)
    (yes : Ratio (E.whereOn (fun x => a x=true)) (fun x => d x))
    (no : Ratio (E.whereOn (fun x => a x=false)) (fun x => d x)) : Ratio E d :=
  ⟨Signed.cases t yes.1 no.1,Binary.cases t yes.2 no.2⟩

theorem find_digit (x k : Nat) :
    (if (2*(x/2^(k+1))+1)*2^k ≤ x then 2*(x/2^(k+1))+1 else 2*(x/2^(k+1)))=x/2^k := by
  simpa using div_digit x 1 k

theorem Binary.search (cap : Binary E g) (h : ∀ x, f x ≤ g x)
    (test : ∀ {Y : Type} {G : Env Y} {r : Y → X} {v : Y → Nat}, Ext E G r →
      Binary G v → (∀ y, 0<v y ∧ v y ≤ g (r y)) → Bit G (fun y => decide (v y≤f (r y)))) :
    Binary E f := by
  obtain ⟨l,s,t⟩ := cap.fits
  let v := fun x j => f x/2^(l x-j)
  have a (x : X) := Nat.lt_of_le_of_lt (h x) (t x)
  apply Binary.eq (f:=fun x => v x (l x)) _ (by simp [v])
  apply Binary.loop (v:=v) s ((Binary.const 0).eq (by intro x;simp [v,Nat.div_eq_of_lt (a x)]))
    s (fun x _ _ => Nat.lt_of_le_of_lt (Nat.div_le_self ..) (a x))
  intro Y G r j e d k old
  let c := fun y => (2*v (r y) (j y)+1)*2^(l (r y)-(j y+1))
  have next := old.double.add (.const 1)
  have q : Binary G c := next.mul (((s.lift e).sub k.succ).twoPow)
  have m : Bit G (fun y => decide (c y≤f (r y))) := by
    apply Bit.cases (q.le (cap.lift e))
    · let b := G.restrict (fun y => decide (c y ≤ g (r y))=true)
      exact test (e.join b) (q.lift b)
        (fun y => ⟨Nat.mul_pos (Nat.succ_pos _) (Nat.two_pow_pos _),of_decide_eq_true y.property⟩)
    apply (Bit.const false).eq
    intro y;have := of_decide_eq_false y.property
    have := h (r y);simp;omega
  apply (m.bin next old.double).eq
  intro y
  have := d y
  simp only [c,v,decide_eq_true_eq]
  rw [show l (r y)-j y=l (r y)-(j y+1)+1 by omega]
  exact find_digit ..

theorem Num.powInt (p : Num E f) : Signed E (fun x => (2:Int)^f x) :=
  p.twoPow.cast.eq (by intro;simp)

theorem Num.powRat (p : Num E f) : Ratio E (fun x => (2:Rat)^f x) :=
  p.powInt.rat.eq (by intro;simp [Rat.intCast_pow])

end Uniform
