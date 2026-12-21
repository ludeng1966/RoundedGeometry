import PhaseJoin

/-! Evaluate length and summary together. This avoids materializing
a possibly large replication factor, even on an empty base. -/
namespace Wiring.Phase.Slices.Stack
open DAG Meter
variable {R α : Type} [DecidableEq R] {rows : List R} {v w n m N j k : Nat}
variable {p q : Value R}

structure Packet (R : Type) where
  len : Nat
  val : Value R
  cells : Nat

def Packet.sound (v n : Nat) (p : Value R) (c : Nat) (x : Packet R) :=
  x.len = n ∧ x.val = p ∧ Fits v n p ∧ x.cells ≤ c

def combine (rows : List R) (w : Nat) (a b : Packet R) :=
  let u := Serial.plus w a.len b.len 0
  let z := join rows w a.val b.val
  Packet.mk u.1 z.1 (u.2+z.2+1)

def pairMax (v w : Nat) := joinMax v w+w+2

theorem combine_ok {a b : Packet R} {c d : Nat} (sz : fields rows v) (lim : Limit v N w)
    (enough : n+m ≤ N) (h : a.sound v n p c) (t : b.sound v m q d) :
    (combine rows w a b).sound v (n+m) (chain rows p q) (pairMax v w) := by
  obtain ⟨l,x,z,_⟩ := h
  obtain ⟨u,y,r,_⟩ := t
  obtain ⟨e,g,f⟩ := join_ok sz lim enough z r
  have i := lim.1
  have s := Serial.plus_ok (show n<2^w by omega) (show m<2^w by omega) (Nat.zero_le 1)
  simp only [Packet.sound,combine,l,u,x,y,s,Nat.add_zero,pairMax]
  exact ⟨trivial,e,e ▸ g,by omega⟩

def times (rows : List R) (w : Nat) (a : Packet R) : Schedule → Packet R
  | .zero => ⟨0,none,1⟩
  | .bit s b =>
    let x := times rows w a s
    let y := combine rows w x x
    if b then
      let z := combine rows w a y
      ⟨z.len,z.val,x.cells+y.cells+z.cells+1⟩
    else ⟨y.len,y.val,x.cells+y.cells+1⟩

def timesMax (v w : Nat) := pairMax v w+1

theorem times_ok {a : Packet R} {c : Nat} (sz : fields rows v) (lim : Limit v N w)
    (h : a.sound v n p c) (s : Schedule) (enough : factor s * n ≤ N) :
    (times rows w a s).sound v (factor s*n) (power none p (chain rows) s)
      (1+rounds s*timesMax v w) := by
  induction s with
  | zero => simp [times,Packet.sound,factor,power,Fits,rounds]
  | bit s b ih =>
    rw [factor_bit,Nat.add_mul,Nat.add_mul] at enough ⊢
    have g := ih (by omega)
    have q := combine_ok sz lim (by omega) g g
    cases b
    · simp only [times,rounds,power,Bool.toNat_false,Nat.zero_mul,Nat.zero_add,
        Bool.false_eq_true,↓reduceIte,Nat.add_zero,Nat.succ_mul]
      refine ⟨q.1,q.2.1,q.2.2.1,?_⟩
      have := g.2.2.2; have := q.2.2.2
      dsimp only
      unfold timesMax at *
      omega
    rw [Bool.toNat_true,Nat.one_mul] at enough
    have t := combine_ok sz lim enough h q
    simp only [times,rounds,power,Bool.toNat_true,Nat.zero_mul,Nat.zero_add,↓reduceIte,Nat.succ_mul]
    refine ⟨t.1,t.2.1,t.2.2.1,?_⟩
    have := g.2.2.2; have := q.2.2.2; have := t.2.2.2
    dsimp only
    unfold timesMax at *
    omega

def nonzero : Schedule → Bool
  | .zero => false
  | .bit s b => b || nonzero s

theorem nonzero_iff (s : Schedule) : nonzero s ↔ 0<factor s := by
  induction s with
  | zero => exact by decide
  | bit s b ih =>
    simp only [nonzero,factor_bit,Bool.or_eq_true,ih]
    cases b <;> simp <;> omega

end Wiring.Phase.Slices.Stack
