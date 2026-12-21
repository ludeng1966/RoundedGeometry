import PhaseReport

/-! A concrete topologically ordered array of gates. Address 0 is
the empty value. Array entry i defines address i+1 and can only
access addresses no greater than i. -/
namespace Wiring.Phase.Slices.Graph
open DAG
variable {α β : Type} {N k l a b j i : Nat}

inductive Node where
  | load (pos : Nat)
  | combine (left right : Nat)
  deriving Repr, DecidableEq

abbrev Table := Array Node

structure Root where
  code : Table
  addr : Nat
  deriving Repr, DecidableEq

structure Algebra (β : Type) where
  zero : β
  atPos : Nat → β
  join : β → β → β

def Node.Safe (N i : Nat) : Node → Prop
  | .load j => j < N
  | .combine a b => a ≤ i ∧ b ≤ i

def Wired (N : Nat) (T : Table) := ∀ i (h : i<T.size), Node.Safe N i T[i]

def Root.Safe (N : Nat) (r : Root) := Wired N r.code ∧ r.addr ≤ r.code.size

def Node.eval (m : Algebra β) (v : Array β) : Node → β
  | .load j => m.atPos j
  | .combine a b => m.join (v[a]?.getD m.zero) (v[b]?.getD m.zero)

def values (m : Algebra β) (T : Table) :=
  T.foldl (fun v d => v.push (Node.eval m v d)) #[m.zero]

def peek (m : Algebra β) (T : Table) (i : Nat) := (values m T)[i]?.getD m.zero
def Root.eval (m : Algebra β) (r : Root) := peek m r.code r.addr

variable {T U V : Table} {d : Node} {r : Root} {x y : β} {m : Algebra β}

theorem wired_push (t : Wired N T) (h : Node.Safe N T.size d) : Wired N (T.push d) := by
  intro i a
  by_cases l : i<T.size
  · rw [Array.getElem_push_lt l]
    exact t i l
  rw [Array.size_push] at a
  have e : i=T.size := by omega
  subst i
  rw [Array.getElem_push_eq]
  exact h

theorem table_induction {p : Table → Prop} (e : p #[])
    (s : ∀ (T : Table) (d : Node), p T → p (T.push d)) (T : Table) : p T := by
  have h (L : List Node) : p L.reverse.toArray := by
    induction L with
    | nil => exact e
    | cons d L ih =>
      rw [List.reverse_cons]
      simpa using s _ d ih
  simpa using h T.toList.reverse

theorem values_push (m : Algebra β) (T : Table) (d : Node) :
    values m (T.push d) = (values m T).push (d.eval m (values m T)) := by
  unfold values;rw [Array.foldl_push]

theorem values_size (m : Algebra β) (T : Table) : (values m T).size=T.size+1 := by
  induction T using table_induction with
  | e => rfl
  | s T d ih => rw [values_push,Array.size_push,ih,Array.size_push]

theorem earlier (m : Algebra β) (d : Node) (h : i≤T.size) :
    peek m (T.push d) i=peek m T i := by
  unfold peek
  rw [values_push,Array.getElem?_push,ite_eq_right]
  rw [values_size];omega

theorem zero (m : Algebra β) (T : Table) : peek m T 0 = m.zero := by
  induction T using table_induction with
  | e => rfl
  | s T d ih => rw [earlier _ _ (Nat.zero_le _),ih]

theorem last (m : Algebra β) (T : Table) (d : Node) :
    peek m (T.push d) (T.size+1)=d.eval m (values m T) := by
  unfold peek
  rw [values_push,← values_size m T,Array.getElem?_push_size]
  rfl

end Wiring.Phase.Slices.Graph
