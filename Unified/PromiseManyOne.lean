import Unified.PromiseSource

/-! The lower-bound map is total on Boolean strings. It neither uses a
truth oracle nor promises that a malformed formula will be well formed.
Noncanonical and invalid source strings are mapped to a fixed no input. -/
open Lean.Grind Std
namespace Unified
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
open RN Wiring Wiring.Frame Margin
namespace Rails
variable {f : Formula} {t : Nat} {e : K}

open Pillar
namespace Endpoint
attribute [local instance] Semiring.natCast Ring.intCast
variable {p q : Site} {k l x z : Int} {j : Nat} {v : Port} {b c : Bool}

open Bits
namespace Source

def rejectFormula : Formula where
  n := 1
  m := 2
  depth := by decide
  pairs := by decide
  even := by decide
  universal _ := false
  outer := rfl
  variableAt _ _ := 0
  positive c _ := decide (c=0)
  scope := fun _ _ _ _ => by decide

theorem reject_false : ¬ Truth rejectFormula := by
  rw [← evaluate_iff]
  decide +kernel

def Accept (s : Stream) := ∃ f, read s = some f ∧ Truth f

def normalize (s : Stream) : Formula := (read s).getD rejectFormula

theorem source_equiv (s : Stream) : Truth (normalize s) ↔ Accept s := by
  unfold normalize Accept
  cases read s <;> simp [reject_false]

theorem source_write (f : Formula) : Accept (write f) ↔ Truth f := by
  simp [Accept,read_write,restore_truth]

theorem dimensions (s : Stream) :
    (normalize s).n ≤ s.length+1 ∧ (normalize s).m ≤ s.length+2 := by
  unfold normalize
  cases t : read s with
  | none =>
    change 1 ≤ _ ∧ 2 ≤ _
    omega
  | some q =>
    have := read_size t
    change q.n ≤ _ ∧ q.m ≤ _
    omega

end Source

open Source

def manyOne (s : Stream) : Stream := emitBits (normalize s)

def polynomial (n : Nat) := bitBound (n+1) (n+2)

theorem output_size (s : Stream) : (manyOne s).length ≤ polynomial s.length := by
  have := dimensions s
  apply Nat.le_trans (quadratic (normalize s))
  unfold polynomial bitBound
  exact Nat.add_le_add (by omega) (Nat.mul_le_mul (by omega) (by omega))

theorem many_one (complete : CompleteD K) (s : Stream) :
    (manyOne s).length ≤ polynomial s.length ∧
    (CodeClass K (manyOne s) true ↔ Accept s) ∧
    (CodeClass K (manyOne s) false ↔ ¬ Accept s) := by
  obtain ⟨_,_,_,_,a,b⟩ := encoded_reduction complete (normalize s)
  rw [source_equiv] at a b
  exact ⟨output_size s,a,b⟩

theorem output_promised (complete : CompleteD K) (s : Stream) :
    (CodeClass K (manyOne s) true ∨ CodeClass K (manyOne s) false) ∧
    ¬ (CodeClass K (manyOne s) true ∧ CodeClass K (manyOne s) false) := by
  obtain ⟨_,a,b⟩ := many_one complete s
  exact ⟨by rw [a,b]; exact Classical.em _,disjoint K⟩

theorem string_spectrum (complete : CompleteD K) (s : Stream) :
    ∃ I, readBits3 (manyOne s) = some I ∧ I.Legal ∧ SupOne (I.R (K:=K)) ∧
      ∀ r : K, I.R r ↔ 0 ≤ r ∧ (r < 1 ∨ (r=1 ∧ Accept s)) := by
  refine ⟨instanceOf (normalize s),roundtrip _,legal_star _,promised _,?_⟩
  intro r
  rw [← source_equiv]
  exact exact_spectrum complete _ _


end Endpoint
end Rails
end Unified
