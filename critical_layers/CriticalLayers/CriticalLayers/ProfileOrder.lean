import CriticalLayers.ProfileRealization

/-! Eliminate the quantifier over actual radii using the total order
on endpoint spectra. The comparisons use no appeal to completeness. -/
open Lean.Grind Std RN Unified
namespace CriticalLayers.Profile
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
variable {d n : Nat}
variable {H : Matrix K n} {B D : Bits n} {i j k : Fin n}
variable {u v r t a b : K} {x y z : VecD K (n+1)}


def below (u : K) (v : Bool) (w : K) (z : Bool) :=
  u < w ∨ (u=w ∧ (v=true → z=true))

def Tests (H : Matrix K n) (B : Bits n) :=
  (∀ i j, below (H i j) (B i j) (H j i) (B j i)) ∧
  (∀ i j k, below (H i j) (B i j) (H i k) (B i k) ∨
             below (H j k) (B j k) (H i k) (B i k))

variable {l m p : Bool}

theorem below_total (a b : K) (l m : Bool) : below a l b m ∨ below b m a l := by
  unfold below; grind

theorem below_imp (h : below a l b m) (z : within a l r) : within b m r := by
  unfold below within at *
  grind

theorem below_iff (nb : 0 ≤ b) : below a l b m ↔
    ∀ r, 0 ≤ r → within a l r → within b m r := by
  refine ⟨fun _ _ _ => below_imp ‹_›,?_⟩
  intro h
  by_cases lt : a < b
  · exact .inl lt
  by_cases eq : a = b
  · refine .inr ⟨eq,?_⟩
    intro t
    have w := h b nb (.inr ⟨eq.symm,t⟩)
    unfold within at w
    grind
  have k := h ((a+b)/2) (by grind) (.inl (by grind))
  have := k.le
  grind

theorem tests_iff (nonneg : ∀ i j, 0 ≤ H i j) : Tests H B ↔ Coherent H B := by
  constructor
  · rintro ⟨sym,tr⟩
    constructor
    · intro r _ i j h
      exact below_imp (sym i j) h
    intro r _ i j k h g
    rcases tr i j k with a | b
    · exact below_imp a h
    exact below_imp b g
  intro ok
  refine ⟨fun i j => (below_iff (nonneg j i)).mpr (fun r nr w => ok.rev nr w),?_⟩
  intro i j k
  rcases below_total (H i j) (H j k) (B i j) (B j k) with m|m
  · exact .inl ((below_iff (nonneg _ _)).mpr
      (fun r nr v => ok.join nr v (below_imp m v)))
  exact .inr ((below_iff (nonneg _ _)).mpr
      (fun r nr v => ok.join nr (below_imp m v) v))

theorem feasible_iff (complete : CompleteD K) (nonneg : ∀ i j, 0 ≤ H i j) :
    Tests H B ↔ ∃ d, ∃ (S : VecD K d → Prop) (p : Fin n → VecD K d), Realizes H B S p := by
  obtain ⟨_,_,_,_,_,_,_,_,all⟩ := universal complete H nonneg
  exact (tests_iff nonneg).trans (all B).2

theorem realizes_iff (complete : CompleteD K) (s : Scale H a) :
    Realizes H B (space H a B) (pins a) ↔ Tests H B :=
  (realizes complete s).trans (tests_iff s.low).symm

end CriticalLayers.Profile
