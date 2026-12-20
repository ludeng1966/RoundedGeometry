import CriticalLayers.ProfileOrder
import CriticalLayers.TableRecovery

/-! An exact bridge between abstract nonnegative endpoints and Lean
solver reports. Empty spectra must be represented by none. -/
open Lean.Grind Std RN
namespace CriticalLayers.Profile
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
variable {d n : Nat}

open FiltrationCode FiltrationCode.Solver
variable {T : Table n} {o : Answer}
variable {S : VecD K d → Prop} {p q : VecD K d}
variable {H : Matrix K n} {B D : Bits n} {i j k : Fin n}
variable {u v r t a b : K} {x y z : VecD K (n+1)}


def sound (o : Answer) := 0 ≤ value o ∧ restore (value o) (hit o) = o

def flagsOf (T : Table n) : Bits n := fun i j => hit (T i j)

def actual (K : Type) [Field K] (T : Table n) : Matrix K n :=
  fun i j => ratLineD (value (T i j))

def Valid (T : Table n) :=
  (∀ i j, sound (T i j)) ∧ Tests (heights T) (flagsOf T)

theorem rat_nonneg (v : Rat) : (0 : K) ≤ ratLineD v ↔ 0 ≤ v := by
  have m := rationalLineD (K:=K) |>.order 0 v
  rwa [rationalLineD.zero] at m

theorem rat_equal (u v : Rat) : ratLineD (K:=K) u = ratLineD v ↔ u=v := by
  have a := rationalLineD (K:=K) |>.order u v
  have b := rationalLineD (K:=K) |>.order v u
  grind

theorem rat_below (u v : Rat) (b t : Bool) :
    below (ratLineD (K:=K) u) b (ratLineD v) t ↔ below u b v t := by
  rw [below,below,rat_ltD,rat_equal]

theorem lift_tests : Tests (actual K T) (flagsOf T) ↔ Tests (heights T) (flagsOf T) := by
  simp only [Tests,actual,heights,rat_below]

theorem readout_iff : AnswerSpecD S p q o ↔ sound o ∧
    ∀ r : K, 0 ≤ r → (ArcD (SafeMargin S r) p q ↔
      within (ratLineD (value o)) (hit o) r) := by
  constructor
  · intro h
    refine ⟨⟨(rat_nonneg _).mp (nonnegative h),recover_answer h⟩,?_⟩
    intro r nr
    constructor
    · intro w
      have l := upper h nr w
      by_cases e : r = ratLineD (value o)
      · exact .inr ⟨e,(at_height h).mpr (by rwa [← e])⟩
      exact .inl (by grind)
    rintro (lt|⟨e,m⟩)
    · cases o with
      | none => rw [value,rationalLineD.zero] at lt; grind
      | some z => exact h.1.below _ nr lt
    rw [e]
    exact (at_height h).mp m
  rintro ⟨⟨n0,rec⟩,all⟩
  have u : (0:K) ≤ ratLineD (value o) := (rat_nonneg _).mpr n0
  cases o with
  | none =>
    intro e
    have v := (all 0 (by grind)).mp (by rwa [safe_zeroD])
    simp only [value,hit,rationalLineD.zero,within] at v
    grind
  | some z =>
    obtain ⟨v,b⟩ := z
    simp only [value,hit] at n0 rec all u
    have got : within (ratLineD (K:=K) v) b 0 := by
      by_cases same : v=0
      · subst v
        rw [rationalLineD.zero]
        have t : b=true := by cases b <;> simp [restore] at *
        exact .inr ⟨rfl,t⟩
      have pos : 0 < v := by grind
      have e := (rat_ltD (K:=K) 0 v).mpr pos
      rw [rationalLineD.zero] at e
      exact .inl e
    refine ⟨⟨?_,u,fun r nr l => (all _ nr).mpr (.inl l),
      fun r nr m => ((all _ nr).mp m).le⟩,?_⟩
    · have g := (all _ (by grind : (0:K) ≤ 0)).mpr got
      rwa [safe_zeroD] at g
    rw [all _ u]
    unfold within
    grind

theorem table_iff {xs : Fin n → VecD K d} :
    Exact S xs T ↔ (∀ i j, sound (T i j)) ∧ Realizes (actual K T) (flagsOf T) S xs := by
  constructor
  · intro h
    exact ⟨fun i j => (readout_iff.mp (h i j)).1,fun r nr i j => (readout_iff.mp (h i j)).2 r nr⟩
  rintro ⟨g,w⟩ i j
  exact readout_iff.mpr ⟨g i j,fun r nr => w r nr i j⟩

theorem actual_nonneg (h : ∀ i j, sound (T i j)) (i j : Fin n) :
    0 ≤ actual K T i j := (rat_nonneg _).mpr (h i j).1

theorem valid_of_exact {xs : Fin n → VecD K d} (w : Exact S xs T) : Valid T := by
  obtain ⟨g,z⟩ := table_iff.mp w
  exact ⟨g,(lift_tests (K:=K)).mp ((tests_iff (actual_nonneg g)).mpr z.necessary)⟩

end CriticalLayers.Profile
