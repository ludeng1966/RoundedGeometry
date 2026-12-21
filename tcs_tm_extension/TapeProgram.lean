import NatPoly

/-! Structured programs on finitely many binary stacks.
Only the constant addresses in the program can be touched.
A move pushes or pops one cell, or tests one top symbol (including
blank). The cost in Runs bounds the actual number of these moves,
including control transfers. -/
namespace Uniform
open Counting

abbrev Word := List Bool
abbrev Bank := Nat → Word

def set (s : Bank) (i : Nat) (w : Word) : Bank := fun j => if j=i then w else s j

@[simp] theorem at_set (s : Bank) (i : Nat) (w : Word) : set s i w i = w := by simp [set]
@[simp] theorem off_set {i j : Nat} (s : Bank) (w : Word) (ne : j ≠ i) : set s i w j = s j :=
  ite_eq_right ne
@[simp] theorem set_set (s : Bank) (i : Nat) (u v : Word) : set (set s i u) i v = set s i v := by
  funext k; by_cases h : k=i <;> simp [set,h]
@[simp] theorem set_self (s : Bank) (i : Nat) : set s i (s i) = s := by
  funext k; simp [set]; grind

theorem disjoint {i j : Nat} (s : Bank) (u v : Word) (h : i ≠ j) :
    set (set s i u) j v = set (set s j v) i u := by
  funext k; simp only [set]; split <;> split <;> simp_all

inductive Move where
  | skip
  | pop (i : Nat)
  | push (i : Nat) (b : Bool)

def Move.act (a : Move) (s : Bank) : Bank :=
  match a with
  | .skip => s
  | .pop i => set s i (s i).tail
  | .push i b => set s i (b::s i)

structure Test where
  i : Nat
  see : Option Bool → Bool

def Test.on (t : Test) (s : Bank) : Bool := t.see (s t.i).head?

def more (i : Nat) : Test := ⟨i,Option.isSome⟩
def high (i : Nat) : Test := ⟨i,fun o => o.getD false⟩

inductive Code where
  | doOne (a : Move)
  | seq (p q : Code)
  | cond (t : Test) (yes no : Code)
  | loop (t : Test) (body : Code)

infixr:60 " ;; " => Code.seq
def nop : Code := .doOne .skip
def pop (i : Nat) : Code := .doOne (.pop i)
def push (i : Nat) (b : Bool) : Code := .doOne (.push i b)

inductive Runs : Code → Bank → Bank → Nat → Prop where
  | one (a s) : Runs (.doOne a) s (a.act s) 1
  | seq {p q s u v n m} : Runs p s u n → Runs q u v m → Runs (.seq p q) s v (n+m)
  | choose {t : Test} {p q s u n} : Runs (if t.on s then p else q) s u n →
      Runs (.cond t p q) s u (n+1)
  | exit {t : Test} {p s} : t.on s = false → Runs (.loop t p) s s 1
  | again {t : Test} {p s u v n m} : t.on s = true → Runs p s u n →
      Runs (.loop t p) u v m → Runs (.loop t p) s v (n+m+1)
  | moreTime {p s u n m} : Runs p s u n → n ≤ m → Runs p s u m

namespace Runs
variable {s t v : Bank} {i j n m : Nat} {p q : Code} {b : Bool} {w : Word}

theorem nop_ok (s : Bank) : Runs nop s s 1 := one .skip s

theorem push_ok (e : s i=w) (b : Bool) : Runs (push i b) s (set s i (b::w)) 1 := by
  subst w
  exact one (.push i b) s

theorem pop_ok (e : s i=w) : Runs (pop i) s (set s i w.tail) 1 := by
  subst w
  exact one (.pop i) s

theorem yes {a : Test} (e : a.on s = true) (h : Runs p s t n) (q : Code) :
    Runs (.cond a p q) s t (n+1) := choose (by rw [ite_eq_left e]; exact h)

theorem no {a : Test} (e : a.on s = false) (p : Code) (h : Runs q s t n) :
    Runs (.cond a p q) s t (n+1) := choose (by simp only [e,Bool.false_eq_true,↓reduceIte]; exact h)

theorem length (h : Runs p s t n) (i : Nat) : (t i).length ≤ (s i).length+n := by
  induction h with
  | one a s =>
    cases a <;> simp [Move.act,set] <;> split <;> simp_all <;> omega
  | exit => omega
  | seq | choose | again | moreTime => omega

end Runs
end Uniform
