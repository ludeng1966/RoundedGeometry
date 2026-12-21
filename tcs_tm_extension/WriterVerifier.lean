import WriterJudge
import TuringNormal

/-! Checking a proposed output takes time polynomial in the sum of
the input and candidate lengths. The verifier has no oracle and no
bound on the depth of a legal input. -/
namespace Uniform
open Counting Unified.Rails.Endpoint RN Wiring.Phase Wiring.Phase.Guards Wiring.Phase.Guards.Front
open Lean.Grind Std Rail.Engine Return
namespace TM
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
variable {w : Word} {I : Instance}

open Writer.Interpreter
variable {X : Type} {E : Env X} {u v : X → Word}
variable {p : Program} {y : Word} {n m : Nat}

theorem same_output {z : Word} (a : Halts p w y n) (b : Halts p w z m) : y=z :=
  (a.later (Nat.le_max_left n m)).2.symm.trans (b.later (Nat.le_max_right n m)).2

theorem check_timed {f : Word → Word} {g : Word → Nat} (h : Timed id f g)
    (b : ∀ w, g w≤(f w).length) (a : Calc E u) (z : Calc E v) :
    Bit E (fun x => decide (f (u x)=v x)) := by
  obtain ⟨p,t,d,r⟩ := h
  let k := fun x => (v x).length*t (u x).length
  have s := view_after p a (Calc.nil E) (f:=k) (z.length.mul (a.length.poly d))
  have l := (Num.const p.length).le s.pc
  have y : Calc E (fun x => answer p (k x) (u x) []) :=
    (s.state 2 (by unfold tapes;omega)).right.read
  apply (l.and (y.equal z)).eq
  intro x
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · intro e
    exact same_output (r (u x)) (show Halts p (u x) (v x) (k x) from e)
  intro e
  have g := b (u x)
  rw [e] at g
  have q : Halts p (u x) (f (u x)) (k x) :=
    (r (u x)).later (Nat.mul_le_mul_right _ g)
  exact ⟨q.1,q.2.trans e⟩

theorem certificate_time : Pairs (fun w v => [judge w v]) := by
  apply pairs
  intro X E u v a b
  have z := (valid_fast a).and (check_timed Writer.timed long_enough a b)
  exact Bit.eq z (fun x => (judge_ok (u x) (v x)).symm)

theorem certificate_iff (w v : Word) : judge w v=true ↔
    ∃ I, readBits3 w=some I ∧ I.Legal ∧ Writer.answer w=v := by
  rw [judge_ok,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · intro h; exact ⟨Rail.Engine.read w,(valid_read h.1).1,(valid_read h.1).2,h.2⟩
  rintro ⟨I,b,l,r⟩
  exact ⟨(accepts_book ⟨w,I,b,l⟩).1,r⟩

theorem phase_verify (complete : CompleteD K) :
    Pairs (fun w v => [judge w v]) ∧
    (∀ w v, judge w v=true ↔ ∃ I, readBits3 w=some I ∧ I.Legal ∧ Writer.answer w=v) ∧
    (∀ w v, judge w v=true → ∃ I, readBits3 w=some I ∧ I.Legal ∧ Printed K w I v) ∧
    ∀ w I, readBits3 w=some I → I.Legal → ∃ v, judge w v=true ∧ ∀ u, judge w u=true → u=v := by
  refine ⟨certificate_time,certificate_iff,?_,?_⟩
  · intro w v h
    obtain ⟨I,a,b,rfl⟩ := (certificate_iff w v).mp h
    exact ⟨I,a,b,printed complete a b⟩
  intro w I h a
  refine ⟨Writer.answer w,(certificate_iff ..).mpr ⟨I,h,a,rfl⟩,fun v e => ?_⟩
  obtain ⟨_,_,_,b⟩ := (certificate_iff w v).mp e
  exact b.symm

end TM
end Uniform
