import Unified.PromiseSmallStep

/-! Serialized work states for the refined search. The instance is
read-only and the transition is defined on bit strings. The bound is
for persistent control state. Temporary integer work for a transition
and the read-only instance are accounted for separately. -/
open Lean.Grind Std RN
namespace Unified
namespace Rails
namespace Endpoint
namespace Upper
open Wiring Bits
variable {I : Instance} {s : Stream} {i j u v d m n : Nat}

def cursorCode := pair binary (pair flag (pair flag flag))
def tapeCode := pair stateCode cursorCode

def tape (a : Micro) := tapeCode.put (packState a.1,a.2)

def untape (z : Stream) : Option Micro := do
  let ((v,c),[]) ← tapeCode.get z | none
  return (unpackState v,c)

theorem roundtrip_tape (a : Micro) : untape (tape a) = some a := by
  have u := tapeCode.inverse (packState a.1,a.2) []
  rw [List.append_nil] at u
  simp [untape,tape,u,state_inverse]

def nextTape (s t : Stream) : Stream :=
  match readBits3 s, untape t with
  | some I, some a => tape (tick s.length I a)
  | _, _ => []

def atTime (s : Stream) : Nat → Stream
  | 0 => tape (beginState s.length)
  | k+1 => nextTape s (atTime s k)

theorem tape_exact (h : readBits3 s = some I) (k : Nat) :
    atTime s k = tape (microIter s.length I k (beginState s.length)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [atTime,ih,nextTape,h,roundtrip_tape,micro_add]
    rfl

def totalBudget (n : Nat) := budget n + 2*depthBound n + 6

theorem cursor_size {c : Cursor} (g : c.1 ≤ span n) :
    (cursorCode.put c).length ≤ 2*depthBound n+6 := by
  obtain ⟨k,x,y,z⟩ := c
  have u := counter_size (d:=depthBound n) (i:=k) g
  rw [cursorCode,pair_size,pair_size,pair_size]
  have f (b : Bool) : (flag.put b).length=1 := rfl
  simp only [f]; omega

theorem memory (h : readBits3 s = some I) (k : Nat) :
    (atTime s k).length ≤ totalBudget s.length := by
  obtain ⟨r,c,_⟩ := micro_sound h k
  rw [tape_exact h,tape,tapeCode,pair_size,totalBudget,Nat.add_assoc]
  exact Nat.add_le_add (all_states h r).2 (cursor_size c)

theorem working (h : readBits3 s = some I) (k : Nat) :
    ∃ a, untape (atTime s k) = some a ∧ Valid I a.1 ∧ a.2.1 ≤ span s.length ∧
      (∀ i j, a.1.1 = .ask 0 i j →
       SmallPoint s.length I i ∧ SmallPoint s.length I j) := by
  have q := micro_sound h k
  rw [tape_exact h]
  refine ⟨_,roundtrip_tape _,q.1.valid (valid_start _ _),q.2.1,?_⟩
  intro i j e
  apply queried (xs:=(microIter s.length I k (beginState s.length)).1.2) h
  rw [← e]
  exact q.1

theorem result_bits (h : readBits3 s = some I) :
    ∃ k, ∀ t, k ≤ t → atTime s t = tape (endState s.length (decideOne s)) := by
  obtain ⟨k,l⟩ := stable_output h
  exact ⟨k,fun t a => by rw [tape_exact h,l t a]⟩

theorem budget_eq (n : Nat) :
    totalBudget n = (6*n+27)*(8*(6*n+26)+15) + 2*(6*n+26)+6 := by
  rw [totalBudget,budget,linear_depth]

variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]

theorem bit_decision (complete : CompleteD K) {b : Bool} (h : CodeClass K s b) :
    (∃ k, ∀ t, k ≤ t → atTime s t = tape (endState s.length b)) ∧
      (∀ t, (atTime s t).length ≤ totalBudget s.length) := by
  have z := promised_result complete h
  obtain ⟨I,m,_⟩ := h
  exact ⟨z ▸ result_bits m,memory m⟩

end Upper


end Endpoint
end Rails
end Unified
