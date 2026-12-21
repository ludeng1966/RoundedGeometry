/-! Bit-serial arithmetic for the cost interpretation. Natural numbers
represent binary registers. The only operations on an unbounded value
inside a bit step are reading its last bit, shifting it by one, and
appending a bit. Full adder and borrow cells have constant fan-in.
The second coordinate counts the number of bit cells, including one
control cell per recursive invocation. -/
namespace Serial
variable {x y k b w : Nat}

def plus : Nat → Nat → Nat → Nat → Nat × Nat
  | 0,_,_,c => (c,1)
  | k+1,x,y,c =>
    let u := x%2+y%2+c
    let r := plus k (x/2) (y/2) (u/2)
    (2*r.1+u%2,r.2+1)

theorem plus_ok (a : x < 2^k) (d : y < 2^k) (c : b ≤ 1) :
    plus k x y b = (x+y+b,k+1) := by
  induction k generalizing x y b with
  | zero =>
    simp only [Nat.pow_zero] at a d
    simp [plus,show x=0 by omega,show y=0 by omega]
  | succ k ih =>
    rw [Nat.pow_succ] at a d
    rw [plus]
    dsimp only
    rw [ih (by omega) (by omega) (by omega)]
    apply Prod.ext <;> simp only <;> omega

def minus : Nat → Nat → Nat → Nat → (Nat × Nat) × Nat
  | 0,_,_,c => ((0,c),1)
  | k+1,x,y,c =>
    let u := 2+x%2-y%2-c
    let r := minus k (x/2) (y/2) (if u<2 then 1 else 0)
    ((2*r.1.1+u%2,r.1.2),r.2+1)

theorem minus_ok (a : x < 2^k) (d : y < 2^k) (c : b ≤ 1) :
    let r := minus k x y b
    r.1.1 < 2^k ∧ r.1.2 ≤ 1 ∧
    r.1.1+y+b = x+2^k*r.1.2 ∧ r.2 = k+1 := by
  induction k generalizing x y b with
  | zero =>
    simp only [Nat.pow_zero] at a d
    simp [minus,show x=0 by omega,show y=0 by omega,c]
  | succ k ih =>
    rw [Nat.pow_succ] at a d
    let u := 2+x%2-y%2-b
    let v : Nat := if u<2 then 1 else 0
    have h := ih (x:=x/2) (y:=y/2) (b:=v) (by omega) (by omega) (by unfold v; split <;> omega)
    let r := minus k (x/2) (y/2) v
    change r.1.1 < 2^k ∧ r.1.2 ≤ 1 ∧ r.1.1+y/2+v=x/2+2^k*r.1.2 ∧ r.2=k+1 at h
    change 2*r.1.1+u%2 < 2^(k+1) ∧ r.1.2 ≤ 1 ∧
      2*r.1.1+u%2+y+b=x+2^(k+1)*r.1.2 ∧ r.2+1=k+1+1
    have z : u%2+y%2+b=x%2+2*v := by unfold v u; split <;> omega
    rw [Nat.pow_succ,Nat.mul_right_comm (2^k) 2 r.1.2]
    omega

theorem borrow (a : x < 2^k) (d : y < 2^k) :
    let r := minus k x y 0
    (r.1.2 = 0 ↔ y ≤ x) ∧ (y ≤ x → r.1.1 = x-y) ∧ r.2 = k+1 := by
  obtain ⟨l,h,e,c⟩ := minus_ok a d (b:=0) (by omega)
  dsimp only
  rcases (show (minus k x y 0).1.2=0 ∨ (minus k x y 0).1.2=1 by omega) with v|v
  · rw [v,Nat.mul_zero] at e; omega
  rw [v,Nat.mul_one] at e; omega

def times (w : Nat) (x : Nat) : Nat → Nat → Nat × Nat
  | 0,_ => (0,1)
  | k+1,y =>
    let a := times w x k (y/2)
    let z := plus (w+w) (2*a.1) (if y%2=1 then x else 0) 0
    (z.1,a.2+z.2+1)

theorem times_ok (a : x < 2^w) (d : y < 2^k) (h : k ≤ w) :
    times w x k y = (x*y,1+k*(w+w+2)) := by
  induction k generalizing y with
  | zero =>
    rw [Nat.pow_zero] at d; simp [times,show y=0 by omega]
  | succ k ih =>
    rw [Nat.pow_succ] at d
    have g := ih (y:=y/2) (by omega) (by omega)
    have l : 2*(y/2) < 2^w := Nat.lt_of_lt_of_le (by omega : 2*(y/2)<2^k*2)
      (by rw [← Nat.pow_succ];exact Nat.pow_le_pow_right (by decide) h)
    have b : 2*(x*(y/2)) < 2^(w+w) := by
      rw [Nat.pow_add,Nat.mul_left_comm]
      exact Nat.mul_lt_mul_of_lt_of_lt a l
    have u : (if y%2=1 then x else 0) < 2^(w+w) := by
      have := Nat.pow_le_pow_right (n:=2) (by decide) (show w ≤ w+w by omega)
      split <;> omega
    rw [times]; dsimp only; rw [g]; dsimp only
    rw [plus_ok b u (Nat.zero_le 1)]
    have e : x*y = 2*(x*(y/2)) + (if y%2=1 then x else 0) := by
      conv => lhs; rw [show y=2*(y/2)+y%2 by omega,Nat.mul_add,← Nat.mul_left_comm 2 x]
      by_cases t : y%2=1
      · simp [t]
      simp [show y%2=0 by omega]
    rw [Nat.succ_mul k,e]
    simp only [Prod.mk.injEq]; omega

def divide (w : Nat) (y : Nat) : Nat → Nat → (Nat × Nat) × Nat
  | 0,_ => ((0,0),1)
  | k+1,x =>
    let a := divide w y k (x/2)
    let v := 2*a.1.2+x%2
    let m := minus (w+1) v y 0
    let r := if m.1.2=0 then (2*a.1.1+1,m.1.1) else (2*a.1.1,v)
    (r,a.2+m.2+1)

theorem division (a : x < 2^k) (h : 0 < y) (d : y < 2^w) :
    let p := divide w y k x
    x = p.1.1*y+p.1.2 ∧ p.1.2<y ∧ p.2=1+k*(w+3) := by
  induction k generalizing x with
  | zero =>
    rw [Nat.pow_zero] at a
    simp [divide,show x=0 by omega,h]
  | succ k ih =>
    rw [Nat.pow_succ] at a
    let r := divide w y k (x/2)
    let v := 2*r.1.2 + x%2
    have q : x/2 = r.1.1*y+r.1.2 ∧ r.1.2 < y ∧ r.2 = 1+k*(w+3) :=
      ih (by omega)
    have small : v < 2^(w+1) := by rw [Nat.pow_succ]; unfold v; omega
    let m := minus (w+1) v y 0
    have b : (m.1.2=0 ↔ y ≤ v) ∧ (y ≤ v → m.1.1 = v-y) ∧ m.2 = w+1+1 :=
      borrow small (by rw [Nat.pow_succ];omega)
    have e : x = 2*(r.1.1*y)+v := by unfold v; omega
    have u : v < 2*y := by unfold v; omega
    rw [divide]; dsimp only
    change (x = (if m.1.2=0 then (2*r.1.1+1,m.1.1) else (2*r.1.1,v)).1*y+
        (if m.1.2=0 then (2*r.1.1+1,m.1.1) else (2*r.1.1,v)).2) ∧
        (if m.1.2=0 then (2*r.1.1+1,m.1.1) else (2*r.1.1,v)).2<y ∧
        r.2+m.2+1=1+(k+1)*(w+3)
    rw [Nat.succ_mul k]
    split
    · simp only [Nat.succ_mul (2*r.1.1),Nat.mul_assoc 2 r.1.1 y]
      omega
    simp only [Nat.mul_assoc 2 r.1.1 y]
    omega

theorem divide_ok (a : x < 2^w) (h : 0 < y) (d : y < 2^w) :
    divide w y w x = ((x/y,x%y),1+w*(w+3)) := by
  obtain ⟨e,u,b⟩ := division a h d
  let r := divide w y w x
  have c : x/y = r.1.1 := by
    rw [e,Nat.add_comm,Nat.add_mul_div_right _ _ h,
      Nat.div_eq_of_lt u,Nat.zero_add]
  have g := Nat.mod_add_div x y
  rw [c,Nat.mul_comm] at g
  change x = r.1.1*y+r.1.2 at e
  exact Prod.ext (Prod.ext c.symm (by change r.1.2=x%y; omega)) b

end Serial
