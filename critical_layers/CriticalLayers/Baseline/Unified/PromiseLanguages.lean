import Unified.PromiseOldSpectrum

/-!
Four distinct decision statements: the promised bit, membership in each
answer language without an input promise, and membership in the promise.
The latter uses a different reduction. All mappings are total on strings.
-/
open Lean.Grind Std RN
namespace Unified
namespace Rails
namespace Endpoint
namespace Classify
open Wiring Bits Upper
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
variable {I : Instance} {s : Stream} {a b : VecD Rat 3} {i j d : Nat}

def complement (s : Stream) : Stream :=
  match Q.parseTree s with
  | some t => Q.writeTree (.neg t)
  | none => Q.writeTree (.bit true)

theorem complement_eq (s : Stream) :
    (complement s).length ≤ s.length+3 ∧ (Q.AcceptTree (complement s) ↔ ¬ Q.AcceptTree s) := by
  rw [complement,Q.tree_semantics,Q.tree_semantics]
  cases h : Q.parseTree s with
  | none =>
    have k : Q.parseTree (Q.writeTree (.bit true)) = some (.bit true) :=
      Q.parse_tree.mpr ⟨rfl,rfl⟩
    change 3 ≤ _ ∧ _
    simp [k,Q.valid,Q.holds]
  | some t =>
    obtain ⟨u,w⟩ := Q.parse_tree.mp h
    have k : Q.parseTree (Q.writeTree (.neg t)) = some (.neg t) :=
      Q.parse_tree.mpr ⟨u,rfl⟩
    refine ⟨?_,?_⟩
    · change (Q.writeTree (.neg t)).length ≤ _
      rw [Q.writeTree,List.length_append,w,Nat.add_comm]
      exact Nat.le_refl _
    simp [k,Q.valid,Q.holds]

def sendTo (b : Bool) (s : Stream) := Writer.writeTree (if b then s else complement s)

theorem bound_mono {i j : Nat} (h : i ≤ j) : Q.bound i ≤ Q.bound j := by
  unfold Q.bound bitBound
  exact Nat.add_le_add (by omega) (Nat.mul_le_mul (by omega) (by omega))

theorem two_languages (complete : CompleteD K) (b : Bool) (s : Stream) :
    (sendTo b s).length ≤ Q.bound (s.length+3) ∧
    recognized (sendTo b s) = true ∧
    (classify (sendTo b s) = some b ↔ Q.AcceptTree s) ∧
    (classify (sendTo b s) = some (!b) ↔ ¬ Q.AcceptTree s) := by
  let t := if b then s else complement s
  have k : t.length ≤ s.length+3 := by
    unfold t; split
    · omega
    exact (complement_eq s).1
  obtain ⟨l,y,n,_,u,m,a,g,_⟩ := hardness complete t
  refine ⟨Nat.le_trans l (bound_mono k),(recognized_iff complete _).mpr ⟨u,m,a,g⟩,?_⟩
  rw [classify_iff complete,classify_iff complete]
  unfold sendTo
  cases b
  · change (CodeClass K (Writer.writeTree t) false ↔ _) ∧
      (CodeClass K (Writer.writeTree t) true ↔ _)
    rw [n,y]
    have d : t = complement s := rfl
    rw [d,(complement_eq s).2]
    simp
  exact ⟨y,n⟩

theorem three_queries (complete : CompleteD K) (h : readBits3 s = some I) (l : I.Legal) :
    (recognized s = true ↔ SupOne (I.R (K:=K))) ∧
    (classify s = some true ↔ Upper.separate s = true ∧ side true s = false) ∧
    (classify s = some false ↔ side false s = true ∧ Upper.separate s = false) := by
  have dec : Upper.separate s = true ↔ I.R (1:K) := by
    rw [Upper.separate_eq,decision_iff complete h]
  simp only [recognized_iff complete,classify_iff complete,CodeClass,h,
    Option.some.injEq,exists_eq_left',l,true_and,iff_true,Bool.false_eq_true,iff_false,
    ← Bool.not_eq_true,dec,test_below complete h,test_above complete h]
  exact ⟨precise_yes complete I,precise_no complete I⟩

end Classify


end Endpoint
end Rails
end Unified
