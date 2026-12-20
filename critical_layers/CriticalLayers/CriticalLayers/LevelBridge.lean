import CriticalLayers.GapTheorem
import Unified.Levels

/-! Reuse a literal representative list across the interval. Link the
three necessary endpoint checks to the canonical solver answer. -/
open Lean.Grind Std RN Unified
namespace CriticalLayers
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
variable {d : Nat}
open Unified.Filtration
variable {S T U : VecD K d → Prop} {W : CutsD K d} {p q x y : VecD K d}
variable {a b r s t u v e : K} {c : VecD K d → K}
open Unified.Quotients Wiring
open Margin
variable {V : CutsD Rat d} {test : VecD Rat d → Bool} {w : Rat}

theorem core_reps_for_gap (complete : CompleteD K) (grid : OnGrid (embedCutsD V) S)
    (realizes : RealizesD test S) (g : Gap (embedCutsD V) a (ratLineD w))
    (f : FieldOf S c) (layer : Layer a (ratLineD w) c T) :
    Reps T (SameComponentD T) ((representatives V test .limit w).map embedPointD) ∧
    ∀ n, Components T n ↔ (representatives V test .limit w).length = n := by
  have := g.lt
  have := g.nonneg
  have nw : 0 ≤ w := (rat_nonnegD (K:=K) w).mp (by grind)
  have eq : Mode.limit.track S (ratLineD w) = SafeOpenD S (ratLineD w) := by
    simp only [Mode.track,ite_eq_right (show ratLineD (K:=K) w ≠ 0 by grind)]
  have p := (common_strong_retract g grid f layer).self_inclusion.preserves complete
  have rep := representatives_spec complete grid realizes .limit nw
  rw [eq] at rep
  refine ⟨p.reps rep,?_⟩
  intro n
  rw [p.counts,← eq]
  exact count_spec complete grid realizes .limit nw

theorem endpoint_from_labels (complete : CompleteD K) (grid : OnGrid W S)
    (box : BoxBoundD S) (g : Gap W a r) (l : a < s) (k : s < r)
    (hp : SafeOpenD S r p) (hq : SafeOpenD S r q)
    (left : SameComponentD (SafeMargin S s) p q)
    (stop : ¬SameComponentD (SafeMargin (InteriorD S) r) p q) :
    PolyD (SafeOpenD S r) p q ∧ CriticalD S p q r ∧
    ∀ t, 0 ≤ t → (ArcD (SafeMargin S t) p q ↔
      t < r ∨ t = r ∧ SameComponentD (SafeMargin S r) p q) := by
  have := g.nonneg
  have pos : 0 < r := by grind
  have common := (grid.open_grid pos).component_poly
    ((left_preserves g grid complete box l k).reflects hp hq left)
  have lower : LowerPathsD S p q r := fun t n h => (common_path_lower pos common t n h).arc
  have upper (t) (_ : 0 ≤ t) (m : ArcD (SafeMargin S t) p q) : t ≤ r := by
    by_cases h : t ≤ r
    · exact h
    exact False.elim (stop (((arc_thickening_iffD complete (by grind : 0 ≤ r)).mpr
      ⟨t,by grind,m⟩).same complete))
  have zero := lower 0 (by grind) pos
  rw [safe_zeroD] at zero
  refine ⟨common,⟨zero,by grind,lower,upper⟩,?_⟩
  intro t nt
  constructor
  · intro j
    by_cases e : t = r
    · subst t
      exact .inr ⟨rfl,j.same complete⟩
    exact .inl (by have := upper t nt j; grind)
  rintro (lt|⟨rfl,m⟩)
  · exact lower t nt lt
  exact ((grid.closed_grid nt).component_poly m).arc

theorem labels_report (complete : CompleteD K) (grid : OnGrid W S)
    {o : Option (Rat × Bool)} (answer : AnswerSpecD S p q o)
    (critical : CriticalD S p q r) :
    ∃ v bit, o = some (v,bit) ∧ ratLineD v = r ∧
      (bit = true ↔ SameComponentD (SafeMargin S r) p q) ∧
      ¬Beyond o r := by
  have n := critical.nonneg
  have both := both_reports complete grid answer n
  have stop : ¬Beyond o r := by
    intro more
    have w : PolyD (SafeMargin (InteriorD S) r) p q := (both true).mpr more
    have := (critical.strict complete n).mp w.arc
    grind
  cases o with
  | none => exact False.elim (answer critical.zero)
  | some z =>
    obtain ⟨v,bit⟩ := z
    have e := answer.1.unique critical
    have pair := answer.2
    rw [e] at pair
    exact ⟨v,bit,rfl,e,pair.trans ⟨fun m => m.same complete,
      fun m => ((grid.closed_grid n).component_poly m).arc⟩,stop⟩

end CriticalLayers
