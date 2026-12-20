import Unified.PromiseComplete
import Unified.PromiseWriterCost
import Unified.PromiseClock

/-!
Public bit-stream entry points.

* hardness: arbitrary nested QBF, with a clocked writer, exact spectrum
  for both answers, and agreement of the two decision procedures.
* upper: arbitrary promised target, serialized local scans and an
  explicit finite stopping bound. The stored state excludes scratch
  for the arithmetic instructions, whose bit implementation is external.
-/
open Lean.Grind Std
namespace Unified
namespace Rails
namespace Endpoint
open RN Bits
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
variable {s : Stream} {I : Instance} {b : Bool}

namespace Upper

def stopped (n : Nat) (t : Stream) :=
  t == tape (endState n true) || t == tape (endState n false)

def execute (s : Stream) : Nat → Stream → Stream
  | 0, t => t
  | k+1, t => if stopped s.length t then t else execute s k (nextTape s t)

theorem fixed_output (h : readBits3 s = some I) (b : Bool) :
    nextTape s (tape (endState s.length b)) = tape (endState s.length b) := by
  rw [nextTape,h,roundtrip_tape]
  change tape (inject _ (advance I (.done b,[]))) = _
  rw [done_fixed]
  rfl

theorem stopped_fixed (h : readBits3 s = some I) {t : Stream} (q : stopped s.length t = true) :
    nextTape s t=t := by
  simp only [stopped,Bool.or_eq_true,beq_iff_eq] at q
  rcases q with rfl|rfl <;> exact fixed_output h _

theorem run_stopped (h : readBits3 s = some I) {t : Stream} (q : stopped s.length t=true)
    (n : Nat) : runFor s n t=t := by
  induction n with
  | zero => rfl
  | succ n ih => rw [runFor,stopped_fixed h q,ih]

theorem execute_eq (h : readBits3 s = some I) (n : Nat) (t : Stream) :
    execute s n t = runFor s n t := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    rw [execute]
    split
    · exact (run_stopped h (by assumption) _).symm
    rw [ih,runFor]

def separate (s : Stream) : Bool :=
  if (readBits3 s).isSome then
    execute s (limit s.length) (tape (beginState s.length)) == tape (endState s.length true)
  else false

theorem separate_eq (s : Stream) : separate s = decideOne s := by
  rw [← clocked_eq]
  cases h : readBits3 s with
  | none => simp [separate,clocked,h]
  | some I => rw [separate,clocked,execute_eq h]

theorem state_with_timer (h : readBits3 s = some I) (k : Nat) :
    ((atTime s k) ++ binary.put (limit s.length-k)).length ≤ 3*totalBudget s.length+5 := by
  have a := memory h k
  have l := timer_size s.length (Nat.sub_le _ k)
  rw [List.length_append]; omega

end Upper

theorem upper (complete : CompleteD K) (h : CodeClass K s b) :
    Upper.separate s = b ∧
    Upper.atTime s (Upper.limit s.length) = Upper.tape (Upper.endState s.length b) ∧
    (∀ k, ((Upper.atTime s k) ++ binary.put (Upper.limit s.length-k)).length ≤
      3*Upper.totalBudget s.length+5) ∧
    ∃ I, readBits3 s = some I ∧ I.Legal ∧ SearchBounds s I ∧
      ∀ k, ∃ a, Upper.untape (Upper.atTime s k) = some a ∧ Upper.Valid I a.1 ∧
        a.2.1 ≤ Upper.span s.length ∧
        (∀ i j, a.1.1 = .ask 0 i j →
          Upper.SmallPoint s.length I i ∧ Upper.SmallPoint s.length I j) := by
  have q := Upper.promised_result complete h
  obtain ⟨I,m,l,_⟩ := h
  rw [Upper.separate_eq,Upper.at_limit m,q]
  exact ⟨rfl,rfl,Upper.state_with_timer m,I,m,l,search_bounds m,Upper.working m⟩

theorem hardness (complete : CompleteD K) (s : Stream) :
    (Writer.writeTree s).length ≤ Q.bound s.length ∧
    (CodeClass K (Writer.writeTree s) true ↔ Q.AcceptTree s) ∧
    (CodeClass K (Writer.writeTree s) false ↔ ¬ Q.AcceptTree s) ∧
    (Upper.separate (Writer.writeTree s) = true ↔ Q.AcceptTree s) ∧
    ∃ I, readBits3 (Writer.writeTree s) = some I ∧ I.Legal ∧ SupOne (I.R (K:=K)) ∧
      (∀ r : K, I.R r ↔ 0 ≤ r ∧ (r < 1 ∨ (r=1 ∧ Q.AcceptTree s))) ∧
      (∀ b : Bool, ∀ r : K, 0 ≤ r →
        (SafeMargin I.body.Region r (embedPointD (if b then I.target else I.source)) ↔ r ≤ 1)) ∧
      I.body.diagram.solve I.source I.target = some (1,Upper.separate (Writer.writeTree s)) := by
  rw [Writer.tree_eq,Upper.separate_eq]
  obtain ⟨u,y,n,I,m,l,g,w,k⟩ := Q.spectrum complete s
  exact ⟨u,y,n,Q.decision complete s,I,m,l,g,w,k,agreement complete m g⟩

theorem normalized_hardness (complete : CompleteD K) (s : Stream) :
    (Writer.writeNormal s).length ≤ polynomial s.length ∧
    (CodeClass K (Writer.writeNormal s) true ↔ Source.Accept s) ∧
    (CodeClass K (Writer.writeNormal s) false ↔ ¬ Source.Accept s) ∧
    (Upper.separate (Writer.writeNormal s) = true ↔ Source.Accept s) := by
  rw [Writer.normal_eq,Upper.separate_eq]
  obtain ⟨l,y,n⟩ := many_one complete s
  exact ⟨l,y,n,Upper.compose complete s⟩


end Endpoint
end Rails
end Unified
