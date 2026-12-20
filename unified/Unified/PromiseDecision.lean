import Unified.PromiseOracle

/-!
Indexed form of the standard repeated-squaring test used for the
upper bound. The recursion carries a depth and two integer indices.
The vertex and cube lists in the specifications never occur in the
decision code. This is a verification of a classical recurrence,
not a claim about the workspace of the Lean compiler or runtime.
-/
open Lean.Grind Std RN
namespace Unified
namespace Rails
namespace Endpoint
namespace Upper

open Wiring
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
variable {V : CutsD Rat 3} {a b : VecD Rat 3}

open Bits
variable {I : Instance} {i j d : Nat} {s : Stream}

theorem Sq.ends {α : Type} {v : List α} {e : α → α → Bool} {x y : α}
    (h : Sq v e d x y) : x ∈ v ∧ y ∈ v := by
  induction d generalizing x y with
  | zero => rw [Sq] at h; exact ⟨h.1,h.2.1⟩
  | succ d ih =>
    rw [Sq] at h
    obtain ⟨_,_,l,r⟩ := h
    exact ⟨(ih l).1,(ih r).2⟩

def shortLeg (I : Instance) (i j : Nat) :=
  let a := (nodes I).fetch i
  let b := (nodes I).fetch j
  safe I.body a && safe I.body b &&
    (decide (∀ k, a k=b k) || incidence I.body a b)

def bounded (I : Instance) : Nat → Nat → Nat → Bool
  | 0, i, j => shortLeg I i j
  | d+1, i, j => someIndex (fun k => bounded I d i k && bounded I d k j) (nodes I).size

theorem bounded_iff (hi : i < (nodes I).size) (hj : j < (nodes I).size) :
    bounded I d i j = true ↔ Sq (allowed I) (edge I) d ((nodes I).fetch i) ((nodes I).fetch j) := by
  induction d generalizing i j with
  | zero =>
    have eq : (∀ k, (nodes I).fetch i k = (nodes I).fetch j k) ↔
        (nodes I).fetch i = (nodes I).fetch j := ⟨funext,congrFun⟩
    simp only [bounded,shortLeg,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,eq,
      incidence_eq,eligible hi,eligible hj,Sq,and_assoc]
  | succ d ih =>
    rw [bounded,some_iff,Sq]
    constructor
    · rintro ⟨k,hk,e⟩
      obtain ⟨a,b⟩ := Bool.and_eq_true _ _ |>.mp e
      have g := (ih hi hk).mp a
      exact ⟨_,g.ends.2,g,(ih hk hj).mp b⟩
    rintro ⟨m,mem,l,r⟩
    obtain ⟨k,hk,rfl⟩ := ((nodes_spec I).2 m).mp (List.mem_filter.mp mem).1
    exact ⟨_,hk,Bool.and_eq_true_iff.mpr ⟨(ih hi hk).mpr l,(ih hk hj).mpr r⟩⟩

def decideOne (s : Stream) : Bool :=
  match readBits3 s with
  | none => false
  | some I => bounded I (depthBound s.length) 0 1

theorem decision_iff (complete : CompleteD K) (h : readBits3 s = some I) :
    decideOne s = true ↔ I.R (1:K) := by
  have a : 0 < (nodes I).size := by simp [nodes,View.cons]
  have b : 1 < (nodes I).size := by simp [nodes,View.cons]
  rw [decideOne,h]
  change bounded I (depthBound s.length) 0 1 = true ↔ _
  rw [bounded_iff a b,linear_depth]
  exact (bounded_grid complete h).2.2

theorem promised_result {b : Bool} (complete : CompleteD K) (h : CodeClass K s b) :
    decideOne s = b := by
  obtain ⟨_,r,_,_,e⟩ := h
  exact Bool.eq_iff_iff.mpr ((decision_iff complete r).trans e)

theorem compose (complete : CompleteD K) (s : Stream) :
    decideOne (manyOne s) = true ↔ Source.Accept s := by
  have r : readBits3 (manyOne s) = some (instanceOf (Source.normalize s)) := roundtrip _
  rw [decision_iff complete r,← Source.source_equiv]
  exact endpoint complete _

end Upper

end Endpoint
end Rails
end Unified
