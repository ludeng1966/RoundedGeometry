import NodeMeasure
import RowRecord

/-! The all-node invariant. It covers both inputs to every join and
every intermediate result of binary doubling. -/
namespace Wiring.Phase.Slices.Graph
open DAG
variable {α β : Type} {N k l a b j i : Nat}
variable {T U V : Table} {d : Node} {r : Root} {x y : β} {m : Algebra β}

open Stack Uniform.Border
variable {n v w : Nat} {f : Nat → State (Fin n)}

theorem before_push (h : Wired N (T.push d)) :
    Wired N T ∧ Node.Safe N T.size d := by
  constructor
  · intro i l
    have b := h i (by simp;omega)
    rw [Array.getElem_push_lt l] at b
    exact b
  have b := h T.size (by simp)
  rw [Array.getElem_push_eq] at b
  exact b

theorem capped_before (h : Capped N (T.push d)) :
    Capped N T ∧ d.eval weights (values weights T) ≤ N := by
  constructor
  · intro i l
    have b := h i (by simp;omega)
    rwa [earlier _ _ l] at b
  have b := h (T.size+1) (by simp)
  rwa [last] at b

def Sound (v j : Nat) (p : Option (State (Fin n))) := Short p ∧ Fits v j p

theorem sound_join {p q : Option (State (Fin n))} (b : Meter.fields (rows n) v)
    (u : Limit v N w) (s : i+j≤N) (h : Sound v i p) (t : Sound v j q) :
    Sound v (i+j) (chain (rows n) p q) := by
  obtain ⟨z,y,_⟩ := join_ok b u s h.2 t.2
  exact ⟨short_join h.1 t.1,z ▸ y⟩

theorem sound_table (b : Meter.fields (rows n) v) (u : Limit v N w)
    (l : ∀ i, i<N → Sound v 1 (some (f i))) (h : Wired N T) (e : Capped N T) :
    ∀ i, i≤T.size → Sound v (peek weights T i) (peek (summaries (rows n) f) T i) := by
  induction T using table_induction with
  | e =>
    intro i hi
    simp at hi
    subst i
    exact ⟨short_none _,rfl⟩
  | s T d ih =>
    obtain ⟨a,r⟩ := before_push h
    obtain ⟨c,z⟩ := capped_before e
    intro i hi
    rw [Array.size_push] at hi
    rcases Nat.lt_or_eq_of_le hi with t|t
    · have v := Nat.le_of_lt_succ t
      rw [earlier _ _ v,earlier _ _ v]
      exact ih a c i v
    rw [t,last,last]
    cases d with
    | load j => exact l j r
    | combine a₀ b₀ =>
      exact sound_join b u (i:=peek weights T a₀) (j:=peek weights T b₀)
        z (ih a c a₀ r.1) (ih a c b₀ r.2)

theorem Sound.sealed {p : Option (State (Fin n))} (a : Sound v i p)
    (l : i≤N) (b : N*v<2^w) : (contents p).closed < 2^w := by
  have k := a.2
  cases p with
  | none => exact Nat.pow_pos (by decide)
  | some x =>
    have e := k.2.2
    change x.closed < 2^w
    exact Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ _) e)
      (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ l) b)

end Wiring.Phase.Slices.Graph
