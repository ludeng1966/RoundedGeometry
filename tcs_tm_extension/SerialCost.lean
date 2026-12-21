import SerialArithmetic

/-! A quadratic envelope for one unsigned operation, including the
long-division control cells. Euclid's algorithm at most halves the
smaller argument every two remainders. -/
namespace Serial
variable {x y k w : Nat}

def quantum (w : Nat) := 2*(w+2)*(w+2)

theorem costs (a : x < 2^w) (d : y < 2^w) :
    (plus w x y 0).2 ≤ quantum w ∧
    (minus w x y 0).2 ≤ quantum w ∧
    (times w x w y).2 ≤ quantum w ∧
    (0 < y → (divide w y w x).2 ≤ quantum w) := by
  have u := (borrow a d).2.2
  rw [plus_ok a d (Nat.zero_le 1),u,times_ok a d (Nat.le_refl _)]
  have q : quantum w = 2*(w*w)+8*w+8 := by unfold quantum; grind
  have p : 1+w*(w+w+2) ≤ quantum w := by rw [q]; grind
  refine ⟨by rw [q]; dsimp only; omega,by omega,p,?_⟩
  intro b; rw [divide_ok a b d,q]; dsimp only; grind

def euclid (w : Nat) : Nat → Nat → Nat → Nat × Nat
  | 0,x,_ => (x,1)
  | k+1,x,y =>
    if y=0 then (x,1)
    else
      let d := divide w y w x
      let r := euclid w k y d.1.2
      (r.1,r.2+d.2+1)

theorem shrink (x y : Nat) (h : 0 < x%y) (l : 0 < y) :
    2*(y%(x%y)) < y := by
  have b := Nat.mod_lt x l
  have c := Nat.mod_lt y h
  by_cases e : 2*(x%y) ≤ y
  · omega
  rw [Nat.mod_eq_sub_mod (Nat.le_of_lt b),Nat.mod_eq_of_lt (by omega)]
  omega

def euclidMax (w k : Nat) := 1+k*(quantum w+1)

theorem euclid_cost (a : x < 2^w) (d : y < 2^w) (k : Nat) :
    (euclid w k x y).2 ≤ euclidMax w k := by
  induction k generalizing x y with
  | zero => simp [euclid,euclidMax]
  | succ k ih =>
    rw [euclid,euclidMax,Nat.succ_mul k]
    split
    · simp
    rename_i e
    have l : 0<y := by omega
    have u := ih d (Nat.lt_trans (Nat.mod_lt x l) d)
    have b := (costs a d).2.2.2 l
    rw [divide_ok a l d] at b ⊢
    unfold euclidMax at u
    dsimp only at b ⊢; omega

theorem euclid_correct (a : x < 2^w) (d : y < 2^w) (p : y < 2^k) :
    (euclid w (2*k+1) x y).1 = Nat.gcd x y := by
  induction k generalizing x y with
  | zero =>
    rw [Nat.pow_zero] at p
    simp [show y=0 by omega,euclid]
  | succ k ih =>
    rw [Nat.pow_succ] at p
    rw [show 2*(k+1)+1=2*k+1+1+1 by omega,euclid]
    by_cases e : y=0
    · simp [e]
    have l : 0 < y := by omega
    have r := Nat.lt_trans (Nat.mod_lt x l) d
    rw [ite_eq_right e,divide_ok a l d]
    dsimp only
    rw [Nat.gcd_comm x y,Nat.gcd_rec, Nat.gcd_comm (x%y) y,euclid]
    by_cases z : x%y=0
    · simp [z]
    have m : 0<x%y := by omega
    have b := shrink x y m l
    rw [ite_eq_right z,divide_ok d m r]
    dsimp only
    rw [ih r (Nat.lt_trans (Nat.mod_lt _ m) r) (by omega)]
    rw [Nat.gcd_comm y (x%y),Nat.gcd_rec (x%y) y,Nat.gcd_comm]

theorem normalized (a : x < 2^w) (d : y < 2^w) :
    (euclid w (2*w+1) x y).1 = Nat.gcd x y ∧
      (euclid w (2*w+1) x y).2 ≤ euclidMax w (2*w+1) :=
  ⟨euclid_correct a d d,euclid_cost a d _⟩

end Serial
