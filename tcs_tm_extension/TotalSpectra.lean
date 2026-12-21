import Unified.PromiseLanguages

/-! Two total languages over the binary star-guard codec. The spectrum
uses connected components at every field radius, with no rationality
hypothesis on that radius. Malformed or illegal instances are rejected. -/
open Lean.Grind Std RN
namespace Unified.Rails.Endpoint.Total
open Wiring Bits Classify Upper
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
variable {I : Instance} {s : Stream}

def feasible (I : Instance) (r : K) :=
  0 ≤ r ∧ SameComponentD (SafeMargin I.body.Region r)
    (embedPointD I.source) (embedPointD I.target)

theorem feasible_iff (complete : CompleteD K) (I : Instance) (r : K) :
    feasible I r ↔ I.R r := by
  unfold feasible Instance.R Spectrum
  refine and_congr_right fun n => ?_
  have g := I.body.diagram.grid (K:=K)
  rw [Program.semantics] at g
  exact ⟨fun w => ((g.closed_grid n).component_poly w).arc,fun w => w.same complete⟩

def HalfOpen (K : Type) [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K] (s : Stream) :=
  ∃ I, readBits3 s = some I ∧ I.Legal ∧ ∀ r : K, feasible I r ↔ 0 ≤ r ∧ r < 1

def Supremum (K : Type) [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K] (s : Stream) :=
  ∃ I, readBits3 s = some I ∧ I.Legal ∧ SupOne (feasible (K:=K) I)

theorem half_class (complete : CompleteD K) (s : Stream) :
    HalfOpen K s ↔ classify s = some false := by
  rw [classify_iff complete,code_shape]
  simp [HalfOpen,Shape,feasible_iff complete]

theorem sup_class (complete : CompleteD K) (s : Stream) :
    Supremum K s ↔ recognized s = true := by
  rw [recognized_iff complete]
  simp only [Supremum,SupOne,feasible_iff complete]

/-- false selects the half-open spectrum, true selects the supremum test.
Each makes at most two indexed searches. -/
def accept (sup : Bool) (s : Stream) : Bool :=
  match readBits3 s with
  | none => false
  | some I => legal I && side false s && !(if sup then side true s else separate s)

theorem half_decision (complete : CompleteD K) (s : Stream) :
    accept false s = true ↔ HalfOpen K s := by
  rw [half_class complete]
  cases h : readBits3 s with
  | none => simp [accept,h,classify_iff complete,CodeClass]
  | some I =>
    by_cases l : I.Legal
    · rw [(three_queries complete h l).2.2]
      simp [accept,h,legal_iff,l]
    simp [accept,h,legal_iff,l,classify_iff complete,CodeClass]

theorem sup_decision (complete : CompleteD K) (s : Stream) :
    accept true s = true ↔ Supremum K s := by
  rw [sup_class complete]
  cases h : readBits3 s <;> simp [accept,recognized,h]

/-- Both problems use ordinary total reductions. The bypass always has
supremum one, so it cannot by itself reduce QBF to membership in Supremum. -/
theorem reductions (complete : CompleteD K) (s : Stream) :
    (sendTo false s).length ≤ Q.bound (s.length+3) ∧
    (HalfOpen K (sendTo false s) ↔ Q.AcceptTree s) ∧ Supremum K (sendTo false s) ∧
    (promiseReduction s).length ≤ Q.bound s.length ∧
    (Supremum K (promiseReduction s) ↔ Q.AcceptTree s) ∧
    ∃ I, readBits3 (promiseReduction s) = some I ∧ I.Legal ∧
      ∀ r : K, feasible I r ↔ 0 ≤ r ∧ Q.AcceptTree s ∧ r ≤ 1 := by
  obtain ⟨len,ok,n,_⟩ := two_languages complete false s
  obtain ⟨m,v⟩ := recognize_hard complete s
  refine ⟨len,(half_class complete _).trans n,(sup_class complete _).mpr ok,
    m,(sup_class complete _).trans v,old (Q.toFormula s),decode_old _,old_legal _,?_⟩
  intro r
  rw [feasible_iff complete,old_radii complete,Q.program_truth]

/-- In particular, the false-output reduction keeps both probes
individually safe, even when the connected component does not survive. -/
theorem bypass (complete : CompleteD K) (s : Stream) :
    ∃ I, readBits3 (sendTo false s) = some I ∧ I.Legal ∧
      (∀ r : K, feasible I r ↔ 0 ≤ r ∧ (r < 1 ∨ (r=1 ∧ ¬ Q.AcceptTree s))) ∧
      SafeMargin I.body.Region (1:K) (embedPointD I.source) ∧
      SafeMargin I.body.Region (1:K) (embedPointD I.target) := by
  obtain ⟨_,_,_,_,I,m,l,_,eq,b,_⟩ := hardness complete (complement s)
  refine ⟨I,m,l,?_,(b false 1 (by grind)).mpr (by grind),(b true 1 (by grind)).mpr (by grind)⟩
  intro r
  rw [feasible_iff complete,eq,(complement_eq s).2]

end Unified.Rails.Endpoint.Total
