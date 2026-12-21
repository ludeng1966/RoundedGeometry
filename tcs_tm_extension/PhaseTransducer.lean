import RailRegimes

/-! Theorem 3.2 as a statement about one self-halting deterministic
multitape machine. No transition is given the computed depth, plan,
cost, auxiliary certificates or a clock as input. -/
namespace Uniform
open Counting Unified.Rails.Endpoint RN Wiring.Phase Wiring.Phase.Guards Wiring.Phase.Guards.Front
open Lean.Grind Std Rail.Engine Return
namespace TM
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
variable {w : Word} {I : Instance}

theorem phase_output (complete : CompleteD K) (h : readBits3 w=some I) (a : I.Legal) :
    ∀ σ, observe (both w) σ=some (solve a σ) ∧
      Correct K I σ (solve a σ) ∧ (solve a σ).1 < 2^(2*w.length+3) := by
  intro σ
  rw [observe_both]
  exact ⟨(Cost.run_ok h a σ).1,solve_ok complete a σ,Cost.output_bits h a σ⟩

theorem phase_nodes (h : readBits3 w=some I) (a : I.Legal) :
    work w=nodes w I ∧ 0 < nodes w I ∧ nodes w I ≤ nodeLimit I ∧
    nodes w I+nodes w I ≤ 1142 * Cost.volume I := by
  refine ⟨work_ok ⟨w,I,h,a⟩,?_⟩
  rw [nodes_eq h a]
  have b := Cost.plan_volume I
  exact ⟨plan_positive I,(plan_spec I).2,by omega⟩

theorem phase_parameters (h : readBits3 w=some I) (a : I.Legal) :
    let g := extract I
    Cost.spans I ≤ 28*(1+bands I 0+I.body.words.length*(bands I 1+bands I 2)) ∧
    Cost.depth I ≤ 4*w.length ∧ DAG.stitch (g.split (H I)) = g.word 0 (H I) ∧
    DAG.SplitAt (DAG.Levels (Guards.steps (H I)) (Cost.depth I)) (g.split (H I)) := by
  obtain ⟨_,_,b,_,_,_,f,g⟩ := decomposition h a
  exact ⟨b,f,g⟩

theorem phase_fixed (complete : CompleteD K) (d : Nat) :
    PolynomialTime id (limited d) ∧ Computes id (limited d) ∧
    (∀ w, limited d w=failure ↔ ¬∃I,readBits3 w=some I ∧ I.Legal ∧ Cost.depth I ≤ d) ∧
    ∀ w I, readBits3 w=some I → ∀ a : I.Legal, Cost.depth I ≤ d →
      ∀ σ, observe (limited d w) σ=some (solve a σ) ∧ Correct K I σ (solve a σ) := by
  refine ⟨limited_time d,(limited_time d).computes,limited_reject d,?_⟩
  intro w I h a l σ
  rw [limited,ite_eq_left ((meets_iff d w).mpr ⟨I,h,a,l⟩)]
  have z := phase_output complete h a σ
  exact ⟨z.1,z.2.1⟩

theorem theorem_3_2 (complete : CompleteD K) :
    ∃ (p : Program) (t : Nat → Nat), Poly t ∧
    (∀ w, Halts p w (both w) (work w * t w.length) ∧ (both w).length ≤ 6*w.length+19 ∧
      (∀ σ, observe (both w) σ=(Cost.runBits σ w).1) ∧
      (both w=failure ↔ ¬∃I,readBits3 w=some I ∧ I.Legal)) ∧
    (∀ w, (¬∃I,readBits3 w=some I ∧ I.Legal) → Halts p w failure (t w.length)) ∧
    ∀ w I, readBits3 w=some I → ∀ a : I.Legal,
      Halts p w (both w) (nodes w I * t w.length) ∧
      0 < nodes w I ∧ nodes w I ≤ nodeLimit I ∧ nodes w I ≤ 571 * Cost.volume I ∧
      nodes w I+nodes w I ≤ 1142 * Cost.volume I ∧
      (∀ σ, observe (both w) σ=some (solve a σ) ∧
        Correct K I σ (solve a σ) ∧ (solve a σ).1 < 2^(2*w.length+3)) ∧
      (∀ d, Cost.depth I ≤ d → Halts p w (both w) (Cost.fixedMax w.length d * t w.length)) := by
  obtain ⟨p,t,e,h⟩ := both_nodes
  refine ⟨p,t,e,fun w => ⟨h w,both_length w,observe_both w,both_reject w⟩,?_,?_⟩
  · intro w r
    have v := h w
    simpa only [id,work,(no_book w).mpr r,Bool.false_eq_true,↓reduceIte,Nat.one_mul,
      (both_reject w).mpr r] using v
  intro w I b a
  obtain ⟨x,y,z,r⟩ := phase_nodes b a
  have v := h w
  rw [x] at v
  refine ⟨v,y,z,Nat.le_trans z (Cost.node_volume I),r,phase_output complete b a,?_⟩
  intro d l
  apply v.later
  rw [nodes_eq b a]
  exact Nat.mul_le_mul_right _ (Cost.fixed_depth b a l)

end TM
end Uniform
