import BinValue

/-! Full adder and borrow cell. A single scan handles both addition
and truncated subtraction. The carry is the first bit. -/
namespace Uniform
open Counting
variable {X Y Z : Type} {μ : X → Nat} {f g h : X → Nat} {m n k i j : Nat}
variable {E : Env X} {G : Env Y} {F : Env Z} {r : Y → X}
variable {u v w : X → Word} {x : X} {s : Bank}
variable {a b : X → Bool}
open Wiring.Rows
variable {A B : Type} {enc : A → Word} {src : B → Word} {r₁ r₂ : A → Nat}
variable {t t₁ t₂ : A → Word → Bool}
variable {d : Bool} {s₁ s₂ : Word}

def update (minus x y c : Bool) : Bool × Bool :=
  let a := if minus then 2 + x.toNat - y.toNat - c.toNat else x.toNat+y.toNat+c.toNat
  (if minus then decide (a<2) else decide (2≤a),decide (a%2=1))

theorem cell_add (x y c : Bool) :
    (update false x y c).2.toNat + 2*(update false x y c).1.toNat = x.toNat+y.toNat+c.toNat := by
  cases x <;> cases y <;> cases c <;> decide

theorem cell_sub (x y c : Bool) :
    (update true x y c).2.toNat+y.toNat+c.toNat = x.toNat+2*(update true x y c).1.toNat := by
  cases x <;> cases y <;> cases c <;> decide

def scan (minus : Bool) (u v : Word) : Nat → Bool × Word
  | 0 => (false,[])
  | k+1 =>
    let s := scan minus u v k
    let q := update minus (u[k]?.getD false) (v[k]?.getD false) s.1
    (q.1,s.2++[q.2])

@[simp] theorem scan_len (d : Bool) (u v : Word) (k : Nat) : (scan d u v k).2.length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [scan,ih]

theorem scan_add (u v : Word) (k : Nat) :
    val (scan false u v k).2 + 2^k*(scan false u v k).1.toNat =
      val (u.take k)+val (v.take k) := by
  induction k with
  | zero => simp [scan]
  | succ k ih =>
    let x := u[k]?.getD false
    let y := v[k]?.getD false
    have e := congrArg (fun t => 2^k*t) (cell_add x y (scan false u v k).1)
    simp only [Nat.mul_add,← Nat.mul_assoc,x,y] at e
    simp only [scan,val_append,scan_len,val_cons,val_nil,Nat.mul_zero,Nat.add_zero,
      Nat.pow_succ,val_take]
    omega

theorem scan_sub (u v : Word) (k : Nat) :
    val (scan true u v k).2 + val (v.take k) =
      val (u.take k)+2^k*(scan true u v k).1.toNat := by
  induction k with
  | zero => simp [scan]
  | succ k ih =>
    let x := u[k]?.getD false
    let y := v[k]?.getD false
    have e := congrArg (fun t => 2^k*t) (cell_sub x y (scan true u v k).1)
    simp only [Nat.mul_add,← Nat.mul_assoc,x,y] at e
    simp only [scan,val_append,scan_len,val_cons,val_nil,Nat.mul_zero,Nat.add_zero,
      Nat.pow_succ,val_take]
    omega

theorem borrow (a : s₁.length≤k) (b : s₂.length≤k) :
    let q := scan true s₁ s₂ k
    (q.1 = true ↔ val s₁ < val s₂) ∧ val (if q.1 then [] else q.2) = val s₁-val s₂ := by
  have h := scan_sub s₁ s₂ k
  rw [List.take_of_length_le a,List.take_of_length_le b] at h
  have l := val_bound (scan true s₁ s₂ k).2
  rw [scan_len] at l
  dsimp only
  cases e : (scan true s₁ s₂ k).1 <;> simp [e] at h ⊢ <;> omega

theorem Bit.binary {c : X → Bool} (p : Bit E a) (q : Bit E b) (l : Bit E c)
    (op : Bool → Bool → Bool → Bool) : Bit E (fun x => op (a x) (b x) (c x)) := by
  have one (x y : Bool) : Bit E (fun i => op x y (c i)) :=
    (l.select (.const (op x y true)) (.const (op x y false))).eq (by intro i; cases c i <;> rfl)
  have two (x : Bool) : Bit E (fun i => op x (b i) (c i)) :=
    (q.select (one x true) (one x false)).eq (by intro i; cases b i <;> rfl)
  exact (p.select (two true) (two false)).eq (by intro i; cases a i <;> rfl)

def stateBits (d : Bool) (u v : Word) (n : Nat) :=
  (scan d u v n).1 :: (scan d u v n).2

theorem Calc.scan (p : Calc E u) (q : Calc E v) (k : Num E f) (d : Bool) :
    Calc E (fun x => stateBits d (u x) (v x) (f x)) := by
  apply Calc.loop (state:=fun x => stateBits d (u x) (v x)) k (Calc.const [false])
    k.succ.size (by intro x j h; simp [stateBits,h])
  intro Y G r j e _ t old
  have i := (p.lift e).get t false
  have y := (q.lift e).get t false
  have z := old.head false
  have u' := i.binary y z (fun a b c => (update d a b c).1)
  have v' := i.binary y z (fun a b c => (update d a b c).2)
  exact u'.cons (old.tail.append v')

end Uniform
