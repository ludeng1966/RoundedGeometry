import Unified.PromiseSpace

/-!
Public entry points for the promised endpoint problem.

* reduction: every source bit string, both answers, one fixed pair of pins.
* decision: arbitrary target bit strings in the promise, with explicit
  graph, control-stack and sampling bounds.

The input language uses finite integer fields, not a table of all ranks.
The theorems do not identify the Lean runtime with a Turing machine.
-/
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

open Bits Upper
variable {s : Stream}

/-- A failure at the critical radius is genuinely a failure of connection.
Both endpoints individually have the full closed radius one in every case. -/
theorem both_pins (f : Formula) (b : Bool) (n : 0 ≤ e) :
    SafeMargin (instance3 f).Region e (embedPointD (fixed f b)) ↔ e ≤ 1 := by
  rw [semantics_eq,fixed_eq]
  refine ⟨pin_bound n,?_⟩
  intro h
  exact ((attachment f b).down h).ends.1

/-- Input-level many-one result including the spectrum of the decoded
instance and an explicit output length polynomial. -/
theorem reduction (complete : CompleteD K) (s : Stream) :
    (manyOne s).length ≤ polynomial s.length ∧
    (CodeClass K (manyOne s) true ↔ Source.Accept s) ∧
    (CodeClass K (manyOne s) false ↔ ¬ Source.Accept s) ∧
    ∃ I, readBits3 (manyOne s) = some I ∧ I.Legal ∧ SupOne (I.R (K:=K)) ∧
      (∀ r : K, I.R r ↔ 0 ≤ r ∧ (r < 1 ∨ (r=1 ∧ Source.Accept s))) ∧
      SafeMargin I.body.Region (1:K) (embedPointD I.source) ∧
      SafeMargin I.body.Region (1:K) (embedPointD I.target) := by
  obtain ⟨len,y,n⟩ := many_one complete s
  let g := Source.normalize s
  refine ⟨len,y,n,instanceOf g,roundtrip g,legal_star g,promised g,?_,
    probe_safe g false,probe_safe g true⟩
  intro r
  rw [← Source.source_equiv]
  exact exact_spectrum complete _ _

/-- Structural costs of the fixed-radius test on the input string. The
bit count for a state excludes the read-only instance and local arithmetic. -/
structure SearchBounds (s : Stream) (I : Instance) : Prop where
  graph : (nodes I).size ≤ 2^(6*s.length+26)
  faces : ∀ i, (slid I.body i).size+2 ≤ 2^(s.length+4)
  cubes : ∀ a, (cube I.body a).size ≤ 2^(6*s.length+24)
  cuts : ∀ i j, j < (slid I.body i).size →
      FitsRat (4*s.length+5) ((slid I.body i).fetch j)
  values : ∀ u, u < (nodes I).size →
      let p := (nodes I).fetch u
      (∀ i, FitsRat (8*s.length+12) (p i)) ∧
      ∀ v, v < (cube I.body p).size →
        ∀ i, FitsRat (16*s.length+28) ((cube I.body p).fetch v i)
  stack : ∀ c, Runs I (initial (depthBound s.length)) c →
        c.2.length ≤ 6*s.length+26 ∧ (stateBits c).length ≤ budget s.length

theorem search_bounds {I : Instance} (h : readBits3 s = some I) : SearchBounds s I :=
  ⟨(indices h).1,(indices h).2.1,(indices h).2.2,(coordinates h).1,
    (coordinates h).2,fun _ u => all_states h u⟩

theorem decision (complete : CompleteD K) (h : CodeClass K s b) :
    decideOne s = b ∧
    ∃ I, readBits3 s = some I ∧ I.Legal ∧ SearchBounds s I ∧
      Runs I (initial (depthBound s.length)) (.done b,[]) := by
  have ans := promised_result complete h
  obtain ⟨I,m,l,_⟩ := h
  exact ⟨ans,I,m,l,search_bounds m,by rw [← ans]; exact terminate m⟩

theorem normalized (complete : CompleteD K) (f : Formula) :
    (CodeClass K (manyOne (Source.write f)) true ↔ Truth f) ∧
    (CodeClass K (manyOne (Source.write f)) false ↔ ¬ Truth f) := by
  have h := (many_one complete (Source.write f)).2
  rwa [Source.source_write] at h


end Endpoint
end Rails
end Unified
