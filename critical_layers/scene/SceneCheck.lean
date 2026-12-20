import CriticalLayers.ProfileCheck

/- A reference comparison against the named program. The hypotheses on
   H and obs belong to the producer of the evidence, not to Profile.check. -/
open Lean.Grind Std RN Unified

namespace SceneCheck
open CriticalLayers CriticalLayers.FiltrationCode CriticalLayers.FiltrationCode.Solver

variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
variable {d n : Nat}

def accept (T : Table n) (H : Heights n) (obs : Fin n → Fin n → Bool) : Bool :=
  Profile.check T && (List.finRange n).all fun i => (List.finRange n).all fun j =>
    decide (value (T i j) = H i j ∧ hit (T i j) = obs i j)

theorem accept_iff (complete : CompleteD K) (dim : 0 < d) (P : Program d)
    (pins : Fin n → VecD Rat d) (H : Heights n) (obs : Fin n → Fin n → Bool)
    (he : H = heights (answers P pins))
    (tested : ∀ i j, obs i j = true ↔
      ArcD (SafeMargin P.Region (ratLineD (K:=K) (H i j)))
        (embedPointD (pins i)) (embedPointD (pins j))) (T : Table n) :
    accept T H obs = true ↔ T = answers P pins := by
  subst H
  have bits (i j : Fin n) : hit (answers P pins i j) = obs i j :=
    Bool.eq_iff_iff.mpr ((at_height (P.correct complete dim (pins i) (pins j))).trans
      (tested i j).symm)
  simp only [accept,Bool.and_eq_true,List.all_eq_true,List.mem_finRange,forall_const,
    decide_eq_true_eq]
  constructor
  · rintro ⟨ok, entries⟩
    have canonical := ((Profile.check_iff T).mp ok).1
    funext i j
    calc
      T i j = restore (value (T i j)) (hit (T i j)) := (canonical i j).2.symm
      _ = restore (value (answers P pins i j)) (hit (answers P pins i j)) := by
        rw [(entries i j).1,(entries i j).2,bits i j]; rfl
      _ = answers P pins i j := recover_answer (P.correct complete dim (pins i) (pins j))
  · rintro rfl
    exact ⟨Profile.check_program complete dim P pins,fun i j => ⟨rfl,bits i j⟩⟩

theorem decode_accepted (complete : CompleteD K) (dim : 0 < d) (P : Program d)
    (pins : Fin n → VecD Rat d) (H : Heights n) (obs : Fin n → Fin n → Bool)
    (he : H = heights (answers P pins))
    (tested : ∀ i j, obs i j = true ↔
      ArcD (SafeMargin P.Region (ratLineD (K:=K) (H i j)))
        (embedPointD (pins i)) (embedPointD (pins j))) (T : Table n)
    (ok : accept T H obs = true) :
    Solver.read H (send T) = answers P pins := by
  have good := (Bool.and_eq_true _ _).mp ok |>.1
  have eq := (accept_iff complete dim P pins H obs he tested T).mp ok
  rw [he,← eq]
  exact (Profile.checked_codec complete good).2.2.2

end SceneCheck
