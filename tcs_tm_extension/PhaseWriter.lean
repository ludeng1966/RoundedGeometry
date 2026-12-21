import WriterGate

/-! A constructive transport from the guarded bit stream to an explicit
readable DAG in the same V times polynomial time as the two geometric
answers. The output is the literal content of tape 2 at a halting state. -/
namespace Uniform
open Counting Unified.Rails.Endpoint RN Wiring.Phase Wiring.Phase.Guards Wiring.Phase.Guards.Front
open Lean.Grind Std Rail.Engine Return
namespace TM
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
variable {w : Word} {I : Instance}

open Wiring.Phase.Slices

def Printed (K : Type) [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K]
    [Field K] [OrderedRing K] (w : Word) (I : Instance) (v : Word) : Prop :=
  let pair := unpack v
  let r := Graph.read (w.length+2) pair.2
  pair.1=both w ∧ circuitStream w=some pair.2 ∧ r=circuit I ∧
  r.Safe (lengthY I) ∧ r.addr=r.code.size ∧
  r.code.size=nodes w I ∧ pair.2.length=r.code.size*(2*w.length+5) ∧
  v.length ≤ r.code.size*(2*w.length+5)+12*w.length+39 ∧
  0 < r.code.size ∧ r.code.size ≤ 571*Cost.volume I ∧
  (∀ σ, observe pair.1 σ=some (replay I σ r) ∧ Correct K I σ (replay I σ r) ∧
    (replay I σ r).1 < 2^(2*w.length+3)) ∧
  ∀ σ i, i≤r.code.size →
    let x := resultAt I σ i
    let k := 2*w.length+3
    (Border.contents x).closed < 2^k ∧ (Border.record k x).length ≤ 125*(w.length+1)^3 ∧
    ∀ y, (Border.contents y).closed < 2^k → Border.record k x=Border.record k y → x=y

theorem printed (complete : CompleteD K) (h : readBits3 w=some I) (a : I.Legal) :
    Printed K w I (Writer.answer w) := by
  obtain ⟨g,l,d⟩ := Writer.saved ⟨w,I,h,a⟩
  change Graph.read (w.length+2) (Writer.stream w)=circuit I at d
  change (Writer.stream w).length = nodes w I*(2*w.length+5) at l
  obtain ⟨_,safe,last,z,v,_⟩ := circuit_correct complete h a
  simp only [Printed,Writer.unpack_answer,d]
  refine ⟨trivial,g,trivial,safe,last,z,by rw [z,l],?_,?_,v,?_,node_storage h a⟩
  · rw [Writer.answer_length,l,z];have := both_length w;omega
  · rw [z];exact (phase_nodes h a).2.1
  intro σ
  rw [replay_ok a];exact phase_output complete h a σ

theorem phase_writer (complete : CompleteD K) :
    ∃ (p : Program) (t : Nat → Nat), Poly t ∧
    (∀ w, Halts p w (Writer.answer w) (work w*t w.length) ∧
       (Writer.answer w=Writer.failure ↔ ¬∃I,readBits3 w=some I ∧ I.Legal)) ∧
    (∀ w, (¬∃I,readBits3 w=some I ∧ I.Legal) →
       circuitStream w=none ∧ Halts p w Writer.failure (t w.length)) ∧
    ∀ w I, readBits3 w=some I → I.Legal →
      let n := nodes w I * t w.length
      let g := extract I
      p.length ≤ (steps p n (initial w [])).1 ∧
      Printed K w I (answer p n w []) ∧
      Cost.spans I ≤ 28*(1+bands I 0+I.body.words.length*(bands I 1+bands I 2)) ∧
      Cost.depth I ≤ 4*w.length ∧ DAG.stitch (g.split (H I)) = g.word 0 (H I) ∧
      DAG.SplitAt (DAG.Levels (Guards.steps (H I)) (Cost.depth I)) (g.split (H I)) ∧
      ∀ d, Cost.depth I ≤ d → Halts p w (Writer.answer w) (Cost.fixedMax w.length d * t w.length) := by
  obtain ⟨p,t,b,r⟩ := Writer.timed
  refine ⟨p,t,b,fun w => ⟨r w,Writer.reject w⟩,fun w bad => ⟨?_,?_⟩,?_⟩
  · rw [circuitStream,(circuit_reject w).mpr bad];rfl
  · simpa only [id,work,(no_book w).mpr bad,Bool.false_eq_true,↓reduceIte,Nat.one_mul,
      (Writer.reject w).mpr bad] using r w
  intro w I h a
  have e : work w=nodes w I := work_ok ⟨w,I,h,a⟩
  have k : Halts p w (Writer.answer w) (nodes w I*t w.length) := by rw [← e];exact r w
  obtain ⟨z,x,v,y⟩ := phase_parameters h a
  refine ⟨k.1,?_,z,x,v,y,?_⟩
  · rw [k.2];exact printed complete h a
  intro d l
  apply k.later
  rw [nodes_eq h a]
  exact Nat.mul_le_mul_right _ (Cost.fixed_depth h a l)

theorem phase_writer_fixed (complete : CompleteD K) (d : Nat) :
    PolynomialTime id (Writer.restricted (meets d)) ∧
    (∀ w, Writer.restricted (meets d) w=Writer.failure ↔
      ¬∃I,readBits3 w=some I ∧ I.Legal ∧ Cost.depth I ≤ d) ∧
    ∀ w I, readBits3 w=some I → I.Legal → Cost.depth I ≤ d →
      Printed K w I (Writer.restricted (meets d) w) := by
  refine ⟨Writer.fixed d,Writer.restricted_reject d,?_⟩
  intro w I h a l
  rw [Writer.restricted,ite_eq_left ((meets_iff d w).mpr ⟨I,h,a,l⟩)]
  exact printed complete h a

end TM
end Uniform
