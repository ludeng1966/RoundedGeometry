import Unified.PromiseSource

/-!
A direct translation from fully nested QBF to the normalized source.
Variables in the input use de Bruijn indices (0 is the innermost).
The emitted prefix is numbered from the inside out as in Wiring.
The matrix of a subproblem has an activation variable, so that a
disjunction can be compiled without Cartesian products of clauses.
-/
open Wiring
namespace Unified
namespace Rails
namespace Endpoint
namespace Q
open Source

inductive Tree where
  | bit (b : Bool)
  | ref (i : Nat)
  | neg (t : Tree)
  | join (conj : Bool) (l r : Tree)
  | quant (all : Bool) (t : Tree)

def size : Tree → Nat
  | .bit _ | .ref _ => 1
  | .neg t | .quant _ t => size t + 1
  | .join _ l r => size l + size r + 1

def scopeOK (n : Nat) : Tree → Bool
  | .bit _ => true
  | .ref i => decide (i < n)
  | .neg t => scopeOK n t
  | .join _ l r => scopeOK n l && scopeOK n r
  | .quant _ t => scopeOK (n+1) t

def push {α : Type} (x : α) (v : Nat → α) : Nat → α
  | 0 => x
  | i+1 => v i

def op (u : Bool) (x y : Prop) : Prop := if u then x ∧ y else x ∨ y

def holds (v : Assignment) : Tree → Prop
  | .bit b => b=true
  | .ref i => v i
  | .neg t => ¬ holds v t
  | .join c l r => op c (holds v l) (holds v r)
  | .quant u t => op u (holds (push True v) t) (holds (push False v) t)

def valid (t : Tree) := holds (fun _ => False) t

def sign (s : Bool) (x : Prop) : Prop := x ↔ s=true

theorem op_congr {x y z w : Prop} (u : Bool) (h : x ↔ z) (k : y ↔ w) :
    op u x y ↔ op u z w := by rw [h,k]

theorem sign_neg (s : Bool) (x : Prop) : sign (!s) x ↔ sign s (¬x) := by
  cases s <;> simp [sign]

def phase (s u : Bool) := if s then u else !u

theorem sign_op (s u : Bool) (x y : Prop) :
    op (phase s u) (sign s x) (sign s y) ↔ sign s (op u x y) := by
  cases s <;> cases u <;> simp [phase,sign,op] <;> grind

def test (l : Lit) (a : Assignment) := sign l.2 (a l.1)
def sat (c : Clause) (a : Assignment) := test c.1 a ∨ test c.2.1 a ∨ test c.2.2 a
abbrev Pred := Assignment → Prop
def cnf (xs : List Clause) (a : Assignment) := ∀ c ∈ xs, sat c a

def bind (i : Nat) (u : Bool) (p : Pred) (a : Assignment) :=
  op u (p (assign a i true)) (p (assign a i false))

def run (i : Nat) : List Bool → Pred → Pred
  | [], p => p
  | u::qs, p => run (i+1) qs (bind i u p)

theorem run_append (i : Nat) (us vs : List Bool) (p : Pred) :
    run i (us++vs) p = run (i+us.length) vs (run i us p) := by
  induction us generalizing i p with
  | nil => rfl
  | cons u us ih =>
    simp only [List.cons_append,run,List.length_cons,ih]
    rw [show i+1+us.length=i+(us.length+1) by omega]

def Out (i n j : Nat) := j < i ∨ i+n ≤ j
def Fixed (i n : Nat) (q : Pred) :=
  ∀ j, i ≤ j → j < i+n → ∀ a b, q (assign a j b) ↔ q a

theorem Fixed.restrict {i n : Nat} {q : Pred} (e : Fixed i (n+1) q) :
    Fixed (i+1) n q :=
  fun j l r => e j (by omega) (by omega)

theorem fixed_run (i : Nat) (qs : List Bool) (p q : Pred) (e : Fixed i qs.length q)
    (a : Assignment) : run i qs (fun v => p v ∧ q v) a ↔ run i qs p a ∧ q a := by
  induction qs generalizing i p with
  | nil => rfl
  | cons u qs ih =>
    rw [run,run]
    have z : bind i u (fun v => p v ∧ q v) = fun v => bind i u p v ∧ q v := by
      funext v
      apply propext
      have h := e i (by omega) (by simp) v
      simp only [bind,h]
      cases u <;> simp [op] <;> grind
    rw [z]
    exact ih _ _ e.restrict

theorem fixed_before (i : Nat) (qs : List Bool) (p q : Pred) (e : Fixed i qs.length q)
    (a : Assignment) : run i qs (fun v => q v ∧ p v) a ↔ q a ∧ run i qs p a := by
  rw [show (fun v => q v ∧ p v) = (fun v => p v ∧ q v) from funext fun _ => propext (and_comm ..),
    fixed_run i qs p q e,and_comm]

end Q


end Endpoint
end Rails
end Unified
