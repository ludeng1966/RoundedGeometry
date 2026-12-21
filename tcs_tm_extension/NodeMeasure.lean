import NodeLayout

/-! Internal spans are bounded by the completed root span, including
the temporary results of the binary powering schedule. -/
namespace Wiring.Phase.Slices.Graph
open DAG
variable {α β : Type} {N k l a b j i : Nat}
variable {T U V : Table} {d : Node} {r : Root} {x y : β} {m : Algebra β}

def weights : Algebra Nat := ⟨0,fun _ => 1,Nat.add⟩
def Capped (N : Nat) (T : Table) := ∀ i, i≤T.size → peek weights T i ≤ N

theorem Capped.add (h : Capped N T) (d : Node) (v : d.eval weights (values weights T) ≤ N) :
    Capped N (T.push d) := by
  intro i a
  rw [Array.size_push] at a
  rcases Nat.lt_or_eq_of_le a with z|r
  · rw [earlier _ _ (Nat.le_of_lt_succ z)];exact h _ (Nat.le_of_lt_succ z)
  rw [r,last]
  exact v

theorem Capped.merge (h : Capped N T) (a b : Nat)
    (l : peek weights T a + peek weights T b ≤ N) :
    Capped N (T.push (.combine a b)) :=
  h.add _ l

theorem measure_power (n : Nat) (c : Schedule) :
    power weights.zero n weights.join c = factor c * n := by
  induction c with
  | zero => simp [weights,power,factor]
  | bit c b ih =>
    rw [power,factor_bit,Nat.add_mul,Nat.add_mul,ih]
    cases b <;> simp [weights]

theorem capped_power (w : Wired N T) (a : i≤T.size) (u : Capped N T) (c : Schedule)
    (h : factor c * peek weights T i ≤ N) :
    Capped N (powers T i c).code := by
  induction c with
  | zero => exact u
  | bit p b ih =>
    have t := powers_ok w a (m:=weights) rfl p
    rw [factor_bit,Nat.add_mul,Nat.add_mul] at h
    have q := ih (by omega)
    have r := t.result
    rw [measure_power] at r
    have f := q.merge _ _ (show peek weights _ (powers T i p).addr +
      peek weights _ (powers T i p).addr ≤ N by rw [r];omega)
    cases b
    · exact f
    have g := f.merge i ((powers T i p).code.size+1)
    have l := Nat.le_trans a t.grows.before
    apply g
    simp only [Bool.toNat_true,Nat.one_mul] at h
    rw [earlier _ _ l,t.grows.stable i a,last]
    change peek weights T i + (peek weights _ (powers T i p).addr +
      peek weights _ (powers T i p).addr) ≤ N
    rw [r]
    exact h

theorem weighted (P : Plan α) (w : Wired N T) (b : Capped N T) (v : j+P.trace.length≤N) :
    Writes weights N P.cost T (layout T j P).root P.trace.length ∧
      Capped N (layout T j P).root.code := by
  induction P generalizing T j with
  | empty => exact ⟨null _ w _,b⟩
  | seam x =>
    have z : j<N := by simp [Plan.trace] at v;omega
    exact ⟨one _ w (d:=.load j) z,b.add (.load j) (show 1≤N by omega)⟩
  | join p q l r =>
    rw [Plan.trace,List.length_append] at v
    obtain ⟨l₁,l₂⟩ := l w b (j:=j) (by omega)
    obtain ⟨r₁,r₂⟩ := r l₁.grows.wired l₂ (j:=j+p.trace.length) (by omega)
    simp only [layout,layout_span,Plan.trace,List.length_append,Plan.cost,Nat.add_assoc]
    refine ⟨(r₁.addLeft l₁.bound l₁.result).prepend l₁.grows,r₂.merge _ _ ?_⟩
    rw [r₁.grows.stable _ l₁.bound,l₁.result,r₁.result];omega
  | share p c ih =>
    rw [Plan.trace,expansion,copy_size] at v ⊢
    simp only [layout]
    split
    · rename_i e
      rw [e,Nat.zero_mul]
      exact ⟨null _ w _,b⟩
    rename_i e
    have a := Nat.le_mul_of_pos_left p.trace.length (show 0<factor c by omega)
    obtain ⟨l,f⟩ := ih w b (j:=j) (by omega)
    have z := (powers_ok l.grows.wired l.bound l.result c).prepend l.grows
    rw [measure_power] at z
    exact ⟨z,capped_power l.grows.wired l.bound f c (by rw [l.result];omega)⟩

theorem capped_build (P : Plan α) : Capped P.trace.length (build P).code := by
  have e : Capped P.trace.length #[] := by
    intro i l
    simp at l
    rw [l,zero]
    exact Nat.zero_le _
  exact (weighted P (j:=0) (by intro i h;simp at h) e (by simp)).2

end Wiring.Phase.Slices.Graph
