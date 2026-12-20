import Unified.PromiseProjection

/-!
The promised endpoint problem. SupOne is the actual least-upper-bound
property, not an input flag. All geometric statements are uniform over
Dedekind-complete ordered fields. No complexity class is postulated here.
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


def Spectrum (g : Program 3) (a b : VecD Rat 3) (r : K) :=
  0 ≤ r ∧ ArcD (SafeMargin g.Region r) (embedPointD a) (embedPointD b)

def SupOne (R : K → Prop) :=
  (∀ r, R r → r ≤ 1) ∧ ∀ u, (∀ r, R r → r ≤ u) → 1 ≤ u

def Yes (R : K → Prop) := SupOne R ∧ R 1
def No (R : K → Prop) := SupOne R ∧ ¬ R 1

def radii (f : Formula) : K → Prop :=
  Spectrum (instance3 f) (fixed f false) (fixed f true)

theorem radii_eq (f : Formula) (r : K) :
    radii f r ↔ 0 ≤ r ∧ ArcD (SafeMargin (Raw f) r) (pin K f false) (pin K f true) := by
  rw [radii,Spectrum,semantics_eq,fixed_eq,fixed_eq]

/-- Both truth values share the same probes and the same critical value.
The negation case is nonempty even if no endpoint path exists. -/
theorem critical_one (f : Formula) :
    CriticalD (instance3 f).Region (embedPointD (fixed f false))
      (embedPointD (fixed f true)) (1:K) := by
  rw [semantics_eq,fixed_eq,fixed_eq]
  refine ⟨?_,by grind,fun _ _ lt => turn_path f lt,fun _ n arc => pin_bound n arc.ends.1⟩
  have w := turn_path f (e:=(0:K)) (by grind)
  rwa [safe_zeroD] at w

theorem promised (f : Formula) : SupOne (radii (K:=K) f) := by
  have c := critical_one (K:=K) f
  refine ⟨fun r h => c.upper r h.1 h.2,?_⟩
  intro u bound
  have low : 0 ≤ u := bound 0 ⟨by grind,c.below 0 (by grind) (by grind)⟩
  by_cases lt : u < 1
  · have := bound ((u+1)/2) ⟨by grind,c.below _ (by grind) (by grind)⟩
    grind
  grind

theorem endpoint (complete : CompleteD K) (f : Formula) :
    radii f (1:K) ↔ Truth f := by
  rw [radii_eq,and_iff_right (by grind),endpoint_iff complete]

/-- Exact spectrum for every real radius, including the sign check. -/
theorem exact_spectrum (complete : CompleteD K) (f : Formula) (r : K) :
    radii f r ↔ 0 ≤ r ∧ (r < 1 ∨ (r = 1 ∧ Truth f)) := by
  constructor
  · intro w
    have u := (promised f).1 r w
    refine ⟨w.1,?_⟩
    by_cases b : r=1
    · subst r
      exact .inr ⟨rfl,(endpoint complete f).mp w⟩
    exact .inl (by grind)
  rintro ⟨n,h|⟨rfl,t⟩⟩
  · exact ⟨n,(critical_one f).below r n h⟩
  exact (endpoint complete f).mpr t

theorem true_spectrum (complete : CompleteD K) (a : Truth f) :
    radii (K:=K) f = fun r => 0 ≤ r ∧ r ≤ 1 := by
  funext r
  apply propext
  rw [exact_spectrum complete]
  grind

theorem false_spectrum (complete : CompleteD K) (a : ¬ Truth f) :
    radii (K:=K) f = fun r => 0 ≤ r ∧ r < 1 := by
  funext r
  apply propext
  rw [exact_spectrum complete]
  grind

theorem preserves (complete : CompleteD K) (f : Formula) :
    SupOne (radii (K:=K) f) ∧
    (Yes (radii (K:=K) f) ↔ Truth f) ∧ (No (radii (K:=K) f) ↔ ¬ Truth f) := by
  have p := promised (K:=K) f
  exact ⟨p,by rw [Yes,and_iff_right p,endpoint complete],by rw [No,and_iff_right p,endpoint complete]⟩

theorem solver_result (complete : CompleteD K) (f : Formula) :
    (instance3 f).diagram.solve (fixed f false) (fixed f true) = some (1,evaluate f) := by
  apply ((instance3 f).correct complete (by decide) (fixed f false) (fixed f true)).unique
  change CriticalD (instance3 f).Region _ _ (ratLineD (K:=K) 1) ∧
    (evaluate f=true ↔ ArcD (SafeMargin (instance3 f).Region (ratLineD (K:=K) 1)) _ _)
  rw [rat_oneD,evaluate_iff]
  refine ⟨critical_one f,?_⟩
  rw [semantics_eq,fixed_eq,fixed_eq]
  exact (endpoint_iff complete f).symm


end Endpoint
end Rails
end Unified
