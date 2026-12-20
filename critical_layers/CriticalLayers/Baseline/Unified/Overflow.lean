import Unified.Rounding

/-! Exact behavior at the outer thresholds. The finite branch agrees with
the mixed-precision arithmetic used by the error bounds. -/
open Lean.Grind Std
namespace Unified
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
open RN Wiring
attribute [local instance] Semiring.natCast Ring.intCast
variable {F : Rank.Format} {x : Rat} {i j : Int}

def Inside (F : Rank.Format) (x : Rat) :=
  cut F (-limit F-1) < x ∧ x < cut F (limit F)

theorem low_overflow (F : Rank.Format) (x : Rat) :
    extended F x = -limit F-1 ↔ x ≤ cut F (-limit F-1) := by
  have := limit_pos F
  have odd : (-limit F-1)%2 = 0 := by have := limit_odd F; omega
  obtain ⟨l,_,h⟩ := extended_spec F x
  have v := h (-limit F-1) (by omega) (by omega)
  rw [left_iff] at v
  have eq : extended F x = -limit F-1 ↔ extended F x ≤ -limit F-1 := by omega
  rw [eq,← v]; grind

theorem high_overflow (F : Rank.Format) (x : Rat) :
    extended F x = limit F+1 ↔ cut F (limit F) ≤ x := by
  have := limit_pos F
  have odd : limit F%2 ≠ 0 := by have := limit_odd F; omega
  obtain ⟨_,u,h⟩ := extended_spec F x
  have v := h (limit F) (by omega) (by omega)
  rw [left_iff] at v
  have eq : extended F x = limit F+1 ↔ ¬ extended F x ≤ limit F := by omega
  rw [eq,← v]; grind

theorem inside_iff (F : Rank.Format) (x : Rat) :
    Inside F x ↔ Frame.FiniteRank F (extended F x) := by
  have h : Inside F x ↔ ¬ extended F x = -limit F-1 ∧ ¬ extended F x = limit F+1 := by
    rw [low_overflow,high_overflow,Inside]
    grind
  rw [h]
  change _ ↔ -limit F ≤ extended F x ∧ extended F x ≤ limit F
  obtain ⟨a,b,_⟩ := extended_spec F x
  omega

theorem overflow_iff (F : Rank.Format) (x : Rat) :
    round F x = none ↔ x ≤ cut F (-limit F-1) ∨ cut F (limit F) ≤ x := by
  have v : round F x = none ↔ ¬ Inside F x := by
    rw [inside_iff,← finite_iff]
    simp only [round]
    split <;> simp_all
  rw [v,Inside]; grind

theorem projected_index (h : Inside F x) :
    (projected F).index x = extended F x := by
  obtain ⟨a,b,r⟩ := (projected F).rank_spec x
  change -limit F ≤ (projected F).index x at a
  change (projected F).index x ≤ limit F at b
  have t := (inside_iff F x).mp h
  change -limit F ≤ extended F x ∧ extended F x ≤ limit F at t
  have eq (k : Int) (l : -limit F ≤ k) (u : k < limit F) :
      (projected F).index x ≤ k ↔ extended F x ≤ k := by
    rw [← (extended_spec F x).2.2 k (by omega) (by omega),r k l u,left,Mixed.Format.first,
      decide_eq_true_eq]
  rcases (show (projected F).index x < extended F x ∨
      (projected F).index x = extended F x ∨ extended F x < (projected F).index x by omega) with m|m|m
  · have := eq _ a (by omega); omega
  · exact m
  have := eq _ t.1 (by omega); omega

theorem projected_rn (h : Inside F x) :
    Frame.Rounds (unitOf K F) F (ratLineD x) ((projected F).index x) ∧
    ratLineD (K:=K) ((projected F).rn x) =
      RealAxis.centre (unitOf K F) F ((projected F).index x) := by
  refine ⟨?_,lift_value F _⟩
  rw [projected_index h,← round_iff,round]
  have ok := (finite_iff F _).mpr ((inside_iff _ _).mp h)
  simp [ok]

theorem round_some_iff (F : Rank.Format) (x : Rat) (i : Int) :
    round F x = some i ↔ Inside F x ∧ (projected F).index x = i := by
  by_cases h : Inside F x
  · have a := (finite_iff F _).mpr ((inside_iff _ _).mp h)
    rw [projected_index h]
    simp [round,a,h]
  have a : ¬ finite F (extended F x) = true := by rwa [finite_iff,← inside_iff]
  simp [round,a,h]

end Unified
