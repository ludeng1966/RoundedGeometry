import Unified.PromiseQCorrect

/-! From the symbolic gate construction to exactly the three-literal
source language. A single outer existential forces root activation.
Duplicating the clause list makes its length even without assumptions. -/
open Wiring
namespace Unified
namespace Rails
namespace Endpoint
namespace Q
open Source

def aux (t : Tree) := rows 0 (slots t) (fun _ => slots t) true t
def matrixRows (t : Tree) := aux t ++ [unitRow (slots t,true)]
def normalized (t : Tree) : Syntax3 :=
  (order true t ++ [false],matrixRows t ++ matrixRows t)

theorem lens (t : Tree) :
    (normalized t).1.length = slots t+1 ∧
    (normalized t).2.length = 2*((aux t).length+1) := by
  simp [normalized,matrixRows,arity]; omega

theorem respects (t : Tree) : Uses (fun j => j < (normalized t).1.length) (normalized t).2 := by
  rw [(lens t).1]
  have a : Uses (fun j => j < slots t+1) (aux t) := names t (by intros; omega)
    (by omega) (by intro; omega)
  have h : Uses (fun j => j < slots t+1) (matrixRows t) := by
    intro c m
    rcases List.mem_append.mp m with u|u
    · exact a c u
    rw [List.mem_singleton.mp u]
    simp [InRow,unitRow]
  intro c m
  exact (List.mem_append.mp m).elim (h c) (h c)

def part (c : Clause) (i : Nat) := if i=0 then c.1 else if i=1 then c.2.1 else c.2.2

theorem part_eq {w : Syntax3} {c : Nat} (h : c < w.2.length) (i : Nat) :
    entryAt w c i = part w.2[c] i := by
  simp [entryAt,part,h]

theorem well (t : Tree) : Normal (normalized t) := by
  obtain ⟨h,k⟩ := lens t
  refine ⟨by omega,by omega,by omega,?_,(scope_iff _).mpr ?_⟩
  · rw [h,Nat.add_sub_cancel,bit]
    simp [normalized,arity]
  intro c l i _
  rw [part_eq l]
  obtain ⟨a,b,d⟩ := respects t _ (List.getElem_mem l)
  unfold part
  split
  · exact a
  split <;> assumption

def compile (t : Tree) : Formula := formula (normalized t) (well t)

theorem linear (t : Tree) :
    (compile t).n ≤ 2*size t+1 ∧ (compile t).m ≤ 4*size t+2 := by
  change (normalized t).1.length ≤ _ ∧ (normalized t).2.length ≤ _
  rw [(lens t).1,(lens t).2]
  unfold aux
  have := cost t 0 (slots t) (fun _ => slots t) true; omega

theorem to_matrix (w : Syntax3) (g : Normal w) (a : Assignment) :
    Matrix (formula w g) a ↔ cnf w.2 a := by
  have eq (c : Nat) (h : c < w.2.length) (i : Nat) :
      literal (formula w g) a c i ↔ test (part w.2[c] i) a := by
    change test (entryAt w c i) a ↔ _
    rw [part_eq h]
  constructor
  · intro h u m
    obtain ⟨c,d,rfl⟩ := List.mem_iff_getElem.mp m
    obtain ⟨i,l,b⟩ := h c d
    have j := (eq c d i).mp b
    rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl
    · exact .inl j
    · exact .inr (.inl j)
    exact .inr (.inr j)
  intro h c m
  rcases h _ (List.getElem_mem (show c<w.2.length from m)) with u|u|u
  · exact ⟨0,by decide,(eq c m 0).mpr u⟩
  · exact ⟨1,by decide,(eq c m 1).mpr u⟩
  exact ⟨2,by decide,(eq c m 2).mpr u⟩

theorem eval_eq (w : Syntax3) (g : Normal w) (j : Nat) (h : j ≤ w.1.length) :
    Eval (formula w g) j = run 0 (w.1.take j) (cnf w.2) := by
  induction j with
  | zero =>
    rw [List.take_zero,run]
    exact funext fun a => propext (to_matrix _ _ a)
  | succ j ih =>
    have l : j < w.1.length := h
    have q : (formula w g).universal j=w.1[j] := by
      change bit w j = _
      simp [bit,l]
    rw [List.take_succ_eq_append_getElem l,run_append,run,run,List.length_take,
      Nat.min_eq_left (Nat.le_of_lt l),Nat.zero_add]
    funext a
    rw [Eval,q,ih (by omega)]
    rfl

theorem compiled_eq (t : Tree) :
    Truth (compile t) ↔ run 0 (normalized t).1 (cnf (normalized t).2) (fun _ => False) := by
  unfold Truth compile
  change Eval (formula _ _) (normalized t).1.length _ ↔ _
  rw [eval_eq _ _ _ (Nat.le_refl _),List.take_length]

end Q


end Endpoint
end Rails
end Unified
