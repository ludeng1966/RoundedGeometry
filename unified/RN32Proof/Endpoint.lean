import RN32Proof.MarginCompactness

open Lean.Grind Std

namespace RN
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
variable {d : Nat} {S : VecD K d → Prop} {e : K} {p q z : VecD K d}

-- An open cube of positive radius is a union of smaller closed cubes.
def SafeOpenD (S : VecD K d → Prop) (e : K) (z : VecD K d) :=
  ∀ y, BallD z e y → S y

theorem safe_open_iff_lower (he : 0 < e) :
    SafeOpenD S e z ↔ ∀ r, 0 ≤ r → r < e → SafeMargin S r z := by
  constructor
  · intro h r _ hr y hy
    exact h y (fun i => by have := hy i; grind)
  intro h y hy
  obtain ⟨a,ha,la⟩ := finite_radius (fun i => y i - (z i - e))
    (fun i => by have := hy i; grind)
  obtain ⟨b,hb,lb⟩ := finite_radius (fun i => z i + e - y i)
    (fun i => by have := hy i; grind)
  have small : ∃ t : K, 0 < t ∧ t ≤ e ∧ t ≤ a ∧ t ≤ b := by
    by_cases sa : a ≤ b
    · by_cases u : a ≤ e
      · exact ⟨a, by grind⟩
      · exact ⟨e, by grind⟩
    · by_cases u : b ≤ e
      · exact ⟨b, by grind⟩
      · exact ⟨e, by grind⟩
  obtain ⟨t,ht,te,ta,tb⟩ := small
  apply h (e-t) (by grind) (by grind) y
  intro i
  have := la i
  have := lb i
  grind

-- This direction uses a single supplied polygonal path. For the converse see
-- lower_to_connectedD (CompactLimit) and limit_triangleD (ShiftBands).
theorem common_path_lower (he : 0 < e) (w : PolyD (SafeOpenD S e) p q) :
    ∀ r, 0 ≤ r → r < e → ErodedPathD S p q r := by
  intro r hr h
  exact path_monoD (fun _ g => (safe_open_iff_lower he).mp g r hr h) w

-- Two decisions at e characterize the full closed spectrum, including e = 0.
theorem maximum_iff (complete : CompleteD K) (he : 0 ≤ e) :
    (ErodedPathD S p q e ∧ ¬ ErodedPathD (InteriorD S) p q e) ↔
    ∀ r, 0 ≤ r → (ErodedPathD S p q r ↔ r ≤ e) := by
  constructor
  · rintro ⟨yes,no⟩ r _
    constructor
    · intro hr
      by_cases h : r ≤ e
      · exact h
      · exact False.elim (no ((strict_margin_iff_interior complete he).mp
          (strictMargin.mpr ⟨r,by grind,hr⟩)))
    · exact downMargin yes
  intro h
  refine ⟨(h e he).mpr (by grind),?_⟩
  intro hi
  obtain ⟨r,hr,ok⟩ := strictMargin.mp ((strict_margin_iff_interior complete he).mpr hi)
  have := (h r (by grind)).mp ok
  grind

-- Lower feasibility quantifies over paths separately for each smaller radius.
theorem open_spectrum_iff (he : 0 < e) :
    ((∀ r, 0 ≤ r → r < e → ErodedPathD S p q r) ∧ ¬ ErodedPathD S p q e) ↔
    ∀ r, 0 ≤ r → (ErodedPathD S p q r ↔ r < e) := by
  constructor
  · rintro ⟨below,no⟩ r hr
    refine ⟨?_,below r hr⟩
    intro safe
    by_cases h : r < e
    · exact h
    · exact False.elim (no (downMargin safe (by grind)))
  intro h
  exact ⟨fun r hr => (h r hr).mpr,fun w => by
    have := (h e (by grind)).mp w
    grind⟩

theorem common_open_certificate (he : 0 < e)
    (w : PolyD (SafeOpenD S e) p q) (no : ¬ ErodedPathD S p q e) :
    ∀ r, 0 ≤ r → (ErodedPathD S p q r ↔ r < e) :=
  (open_spectrum_iff he).mp ⟨common_path_lower he w,no⟩
end RN
