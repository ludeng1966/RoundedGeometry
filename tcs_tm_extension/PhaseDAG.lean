import NodeStorage
import PhaseTransducer

/-! A shared layout and a single transducer for the two answers.
Only the left and right valuations change. The transducer need not
materialize the serialized table to run. -/
namespace Uniform
open Counting Unified.Rails.Endpoint RN Wiring.Phase Wiring.Phase.Guards Wiring.Phase.Guards.Front
open Lean.Grind Std Rail.Engine Return
namespace TM
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
variable {w : Word} {I : Instance}

open Wiring.Phase.Slices

theorem phase_dag (complete : CompleteD K) :
    ∃ (p : Program) (t : Nat → Nat), Poly t ∧
    (∀ w, (¬∃I,readBits3 w=some I ∧ I.Legal) →
      circuitStream w=none ∧ Halts p w failure (t w.length)) ∧
    ∀ w I, readBits3 w=some I → I.Legal →
    ∃ v, circuitStream w=some v ∧
      let r := Graph.read (w.length+2) v
      r.Safe (lengthY I) ∧ r.addr=r.code.size ∧
      r.code.size=nodes w I ∧ v.length=r.code.size*(2*w.length+5) ∧
      r.code.size ≤ 571*Cost.volume I ∧
      Halts p w (both w) (r.code.size*t w.length) ∧
      (∀ σ, observe (both w) σ=some (replay I σ r) ∧ Correct K I σ (replay I σ r)) ∧
      ∀ σ i, i≤r.code.size →
        let x := resultAt I σ i
        let k := 2*w.length+3
        (Border.contents x).closed < 2^k ∧ (Border.record k x).length ≤ 125*(w.length+1)^3 ∧
        ∀ y, (Border.contents y).closed < 2^k → Border.record k x=Border.record k y → x=y := by
  obtain ⟨p,t,a,_,b,c⟩ := TM.theorem_3_2 complete
  refine ⟨p,t,a,fun w h => ⟨?_,b w h⟩,?_⟩
  · rw [circuitStream,(circuit_reject w).mpr h];rfl
  intro w I h e
  obtain ⟨v,g,s,d⟩ := stream_ok h e
  obtain ⟨_,safe,last,z,l,q⟩ := circuit_correct complete h e
  refine ⟨v,g,?_⟩
  rw [d]
  refine ⟨safe,last,z,?_,l,?_,?_,node_storage h e⟩
  · rw [z,s]
  · rw [z];exact (c w I h e).1
  intro σ
  rw [observe_both];exact q σ

end TM
end Uniform
