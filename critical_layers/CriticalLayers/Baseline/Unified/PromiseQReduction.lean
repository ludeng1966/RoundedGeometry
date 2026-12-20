import Unified.PromiseQCodec
import Unified.PromiseTheorem

/-! End-to-end form for ordinary closed QBF, allowing arbitrary nesting.
The output is the very same star encoding as for the normalized source,
including both fixed probes; the translation only inspects syntax. -/
open Wiring
namespace Unified
namespace Rails
namespace Endpoint
namespace Q
open Source

open RN Lean.Grind Std Bits
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]

def toFormula (s : Stream) := ((parseTree s).map compile).getD rejectFormula
def reduce (s : Stream) := emitBits (toFormula s)

theorem program_truth (s : Stream) : Truth (toFormula s) ↔ AcceptTree s := by
  rw [tree_semantics,toFormula]
  cases h : parseTree s with
  | none => simp [reject_false]
  | some t => simp [truth t (parse_tree.mp h).1]

theorem bad (s : Stream) (h : parseTree s = none) : reduce s = emitBits rejectFormula := by
  simp [reduce,toFormula,h]

theorem program_cost (s : Stream) :
    (toFormula s).n ≤ 2*s.length+1 ∧ (toFormula s).m ≤ 4*s.length+2 := by
  unfold toFormula
  cases h : parseTree s with
  | none =>
    change 1 ≤ _ ∧ 2 ≤ _
    omega
  | some t =>
    have z := write_cost t
    rw [(parse_tree.mp h).2] at z
    have := linear t
    change (compile t).n ≤ _ ∧ (compile t).m ≤ _
    omega

def bound (s : Nat) := bitBound (2*s+1) (4*s+2)

theorem quadratic_bound (s : Stream) : (reduce s).length ≤ bound s.length := by
  apply Nat.le_trans (quadratic (toFormula s))
  have := program_cost s
  unfold bound bitBound
  exact Nat.add_le_add (by omega) (Nat.mul_le_mul (by omega) (by omega))

theorem spectrum (complete : CompleteD K) (s : Stream) :
    (reduce s).length ≤ bound s.length ∧
    (CodeClass K (reduce s) true ↔ AcceptTree s) ∧
    (CodeClass K (reduce s) false ↔ ¬ AcceptTree s) ∧
    ∃ I, readBits3 (reduce s) = some I ∧ I.Legal ∧ SupOne (I.R (K:=K)) ∧
      (∀ r : K, I.R r ↔ 0 ≤ r ∧ (r < 1 ∨ (r=1 ∧ AcceptTree s))) ∧
      ∀ b, ∀ r : K, 0 ≤ r →
        (SafeMargin I.body.Region r (embedPointD (if b=true then I.target else I.source)) ↔ r ≤ 1) := by
  obtain ⟨_,decode,good,sup,yes,no⟩ := encoded_reduction complete (toFormula s)
  rw [program_truth] at yes no
  refine ⟨quadratic_bound s,yes,no,instanceOf (toFormula s),decode,good,sup,?_,?_⟩
  · intro r
    rw [← program_truth]
    exact exact_spectrum complete _ _
  intro b r h
  cases b
  · exact both_pins _ false h
  exact both_pins _ true h

theorem closed_qbf (complete : CompleteD K) (t : Tree) (g : scopeOK 0 t = true) :
    (CodeClass K (reduce (writeTree t)) true ↔ valid t) ∧
    (CodeClass K (reduce (writeTree t)) false ↔ ¬ valid t) := by
  obtain ⟨_,yes,no,_⟩ := spectrum complete (writeTree t)
  have h := parse_tree.mpr (show scopeOK 0 t = true ∧ writeTree t = writeTree t from ⟨g,rfl⟩)
  simp only [yes,no,tree_semantics,h,Option.some.injEq,exists_eq_left',
    iff_self,and_self]

theorem decision (complete : CompleteD K) (s : Stream) :
    Upper.decideOne (reduce s) = true ↔ AcceptTree s := by
  have r : readBits3 (reduce s) = some (instanceOf (toFormula s)) := roundtrip _
  rw [Upper.decision_iff complete r,← program_truth]
  exact endpoint complete _

end Q


end Endpoint
end Rails
end Unified
