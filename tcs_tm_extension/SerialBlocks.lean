import SerialSigned

/-! Shift cells and repeated multiplication by a fixed small constant.
Costs include a terminal test and the recursive control cells. -/
namespace Serial
variable {x y w n b : Nat}

def shift (x : Nat) : Nat → Nat × Nat
  | 0 => (x,1)
  | n+1 =>
    let a := shift x n
    (2*a.1,a.2+1)

theorem shift_ok (x n : Nat) :
    shift x n = (x*2^n,n+1) := by
  induction n with
  | zero => simp [shift]
  | succ n ih =>
    simp only [shift,ih,Nat.pow_succ,Nat.mul_left_comm 2 x,Nat.mul_comm 2 (2^n)]

def cut (w x y : Nat) :=
  let z := minus w x y 0
  (if z.1.2=0 then z.1.1 else 0,z.2+1)

theorem cut_ok (a : x < 2^w) (d : y < 2^w) :
    cut w x y = (x-y,w+2) := by
  obtain ⟨e,u,v⟩ := borrow a d
  simp only [cut,e,v,Prod.mk.injEq]
  constructor
  · split
    · exact u ‹_›
    omega
  trivial

def stepRate (w : Nat) := quantum w + 2*w+10

theorem rate (w : Nat) : quantum w + 2*w + 10 ≤ stepRate w := Nat.le_refl _

def raiseSmall (w b : Nat) : Nat → Nat × Nat
  | 0 => (1,1)
  | n+1 =>
    let r := raiseSmall w b n
    let a := times w r.1 w b
    (a.1,r.2+a.2+1)

theorem raise_ok (a : 0 < b) (d : b < 2^w) (h : b^n < 2^w) :
    (raiseSmall w b n).1 = b^n ∧ (raiseSmall w b n).2 ≤ 1+n*stepRate w := by
  induction n with
  | zero => simp [raiseSmall]
  | succ n ih =>
    have f := Nat.lt_of_le_of_lt (Nat.pow_le_pow_right a (Nat.le_succ _)) h
    obtain ⟨e,g⟩ := ih f
    have t := (costs f d).2.2.1
    rw [raiseSmall,Nat.succ_mul n]
    dsimp only
    rw [e]
    have := rate w
    refine ⟨?_,by omega⟩
    rw [times_ok f d (Nat.le_refl _),Nat.pow_succ]

theorem raise70 {n w : Nat} (l : 7*n < w) (u : 7 ≤ w) :
    (raiseSmall w 70 n).1 = 70^n ∧ (raiseSmall w 70 n).2 ≤ 1+n*stepRate w := by
  have e : 70^n ≤ 2^(7*n) := by
    rw [Nat.pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  exact raise_ok (by decide) (Nat.lt_of_lt_of_le (by decide : 70 < 2^7)
    (Nat.pow_le_pow_right (by decide) u)) (Nat.lt_of_le_of_lt e (Nat.pow_lt_pow_right (by decide) l))

theorem fits {m n w : Nat} (h : m ≤ 2^n) (b : n < w) : m < 2^w :=
  Nat.lt_of_le_of_lt h (Nat.pow_lt_pow_right (by decide) b)

theorem lift {m n w : Nat} (h : m < 2^n) (b : n ≤ w) : m < 2^w :=
  Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) b)

theorem small (w : Nat) : w < 2^w := by
  induction w with
  | zero => decide
  | succ w ih => rw [Nat.pow_succ]; omega

end Serial
