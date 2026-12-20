import Unified.LiveTransport
import Unified.RobustRails
import Evaluation

/-!
The probe spectrum for the emitted instance is known exactly. All
nonempty instances attain one and the same physical radius at fixed
precision and shift. Taking the interior first deletes just that endpoint.
-/
open Lean.Grind Std
namespace Unified
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
open RN Wiring Wiring.Frame Margin
namespace Rails
variable {f : Formula} {t : Nat} {e : K}

theorem raw_iff (complete : CompleteD K) (f : Formula) (t : Nat) :
    ArcD (ShiftedPhysical f K t (words f false 0))
      (ShiftedProbe f K t (start f)) (ShiftedProbe f K t (stop f)) ↔ Truth f :=
  (answer complete f t).nonempty.symm.trans (nonempty complete f t)

theorem exact_closed (complete : CompleteD K) (n : 0 ≤ e) :
    ArcD (SafeMargin (ShiftedPhysical f K t (words f false 0)) e)
      (ShiftedProbe f K t (start f)) (ShiftedProbe f K t (stop f)) ↔
      Truth f ∧ e ≤ step K f t := by
  constructor
  · intro h
    have zero := h.down n
    rw [safe_zeroD] at zero
    refine ⟨(raw_iff complete f t).mp zero,?_⟩
    by_cases s : step K f t < e
    · exact False.elim (separation complete s h)
    grind
  rintro ⟨u,m⟩
  exact (at_threshold u).arc.down m

theorem critical (complete : CompleteD K) (t : Nat) (a : Truth f) :
    CriticalD (ShiftedPhysical f K t (words f false 0))
      (ShiftedProbe f K t (start f)) (ShiftedProbe f K t (stop f)) (step K f t) :=
  ⟨(raw_iff complete f t).mpr a,by have := step_pos K f t; grind,
    fun _ n b => (exact_closed complete n).mpr ⟨a,by grind⟩,
    fun _ n h => ((exact_closed complete n).mp h).2⟩

theorem exact_strict (complete : CompleteD K) (n : 0 ≤ e) :
    ArcD (SafeMargin (InteriorD (ShiftedPhysical f K t (words f false 0))) e)
      (ShiftedProbe f K t (start f)) (ShiftedProbe f K t (stop f)) ↔
      Truth f ∧ e < step K f t := by
  constructor
  · intro h
    have u : Truth f := (raw_iff complete f t).mp
      (h.mono (fun _ g => Erode.inSet (σ:=true) n g))
    exact ⟨u,((critical complete t u).strict complete n).mp h⟩
  rintro ⟨u,m⟩
  exact ((critical complete t u).strict complete n).mpr m

theorem lift_step_size (f : Formula) (t : Nat) :
    ratLineD (K:=K) (step Rat f t) = step K f t := by
  rw [step_eq,step_eq,lift_pow_div]

/-- Equality of the general endpoint result with the independently
defined Boolean reading and the explicit physical radius. -/
theorem exact_answer (complete : CompleteD K) (f : Formula) (t : Nat) :
    solve f t = if evaluate f then some ((2:Rat)^t / (2:Rat)^(prec f+1),true) else none := by
  apply (answer complete f t).unique
  rw [← step_eq]
  split
  · rename_i h
    have u := (evaluate_iff f).mp h
    change CriticalD _ _ _ _ ∧ (true=true ↔ ArcD _ _ _)
    rw [lift_step_size]
    exact ⟨critical complete t u,iff_of_true rfl (at_threshold u).arc⟩
  rename_i h
  exact fun path => h ((evaluate_iff f).mpr ((raw_iff complete f t).mp path))

theorem program_phase (complete : CompleteD K) (n : 0 ≤ e) (σ : Bool) :
    ArcD (Erode (program f t (words f false 0)).Region σ e)
      (embedPointD (probe f t (start f))) (embedPointD (probe f t (stop f))) ↔
      Truth f ∧ (if σ then e < (2:K)^t / (2:K)^(prec f+1)
                 else e ≤ (2:K)^t / (2:K)^(prec f+1)) := by
  rw [semantics,lift_probe,lift_probe,← step_eq]
  cases σ
  · exact exact_closed complete n
  exact exact_strict complete n

end Rails
end Unified
