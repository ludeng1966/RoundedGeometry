import RN32Proof.NearestContact

open Lean.Grind Std
namespace RN
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
variable {d : Nat} {S : VecD K d → Prop} {p q : VecD K d}
variable {W : CutsD K d} {w : List K} {x y z : K}
variable {a b c r s t : K} {γ : K → VecD K d}

structure RunsD (S : VecD K d → Prop) (p q : VecD K d) (γ : K → VecD K d) : Prop where
  start : γ 0 = p
  stop : γ 1 = q
  valid : ∀ t, 0 ≤ t → t ≤ 1 → S (γ t)
  cont : ∀ t, 0 ≤ t → t ≤ 1 → ∀ r : K, 0 < r →
    ∃ δ : K, 0 < δ ∧ ∀ u, 0 ≤ u → u ≤ 1 →
      t-δ < u → u < t+δ → BallD (γ t) r (γ u)

/-- A minimum on the given parametrized path, attained at an actual time. -/
def MinimumD (S : VecD K d → Prop) (γ : K → VecD K d) (r : K) :=
  (∀ t, 0 ≤ t → t ≤ 1 → ∀ c, ClearanceD S (γ t) c → r ≤ c) ∧
  ∃ t, 0 ≤ t ∧ t ≤ 1 ∧ ClearanceD S (γ t) r

omit [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] in
theorem RunsD.arc (h : RunsD S p q γ) : ArcD S p q := ⟨γ,h.start,h.stop,h.valid,h.cont⟩

omit [LawfulOrderLT K] [OrderedRing K] in
theorem MinimumD.unique (h : MinimumD S γ r) (m : MinimumD S γ s) : r=s := by
  obtain ⟨t,a,b,c⟩ := h.2
  obtain ⟨u,v,w,z⟩ := m.2
  have := m.1 t a b _ c
  have := h.1 u v w _ z
  grind

/-- If the minimum were missed, every time would allow a larger radius;
compactness of the same parametrization makes that increase uniform. -/
theorem path_minD (complete : CompleteD K) (dim : 0 < d) (box : BoxBoundD S)
    (h : RunsD S p q γ) : ∃ r, MinimumD S γ r := by
  let B := fun x => 0 ≤ x ∧ ∀ t, 0 ≤ t → t ≤ 1 → ∀ c, ClearanceD S (γ t) c → x ≤ c
  have z : B 0 := ⟨by grind,fun _ _ _ _ v => v.1⟩
  obtain ⟨a,k⟩ := clearance_existsD complete dim box (γ 0)
  obtain ⟨r,u,least⟩ := complete B ⟨0,z⟩ ⟨a,fun _ m => m.2 0 (by grind) (by grind) a k⟩
  have n := u 0 z
  have minp (t) (l : 0 ≤ t) (b : t ≤ 1) (c) (v : ClearanceD S (γ t) c) : r ≤ c :=
    least _ (fun _ y => y.2 t l b c v)
  refine ⟨r,minp,?_⟩
  apply Classical.byContradiction; intro none
  have good (t) (l : 0 ≤ t) (b : t ≤ 1) : SafeMargin (InteriorD S) r (γ t) := by
    obtain ⟨c,w⟩ := clearance_existsD complete dim box (γ t)
    have ne : c ≠ r := by rintro rfl; exact none ⟨t,l,b,w⟩
    have := minp t l b c w
    exact (w.strict complete n).mpr (by grind)
  obtain ⟨s,v,m⟩ := thicken_continuousD complete n γ good h.cont
  have := u s ⟨by grind,fun t l b _ w => ((w.closed (by grind : 0 ≤ s)).mp (m t l b)).1⟩
  grind

theorem MinimumD.lower (m : MinimumD S γ r) (complete : CompleteD K) (dim : 0 < d)
    (box : BoxBoundD S) (pos : 0 < r) (t) (u : 0 ≤ t) (v : t ≤ 1) :
    SafeOpenD S r (γ t) := by
  obtain ⟨c,k⟩ := clearance_existsD complete dim box (γ t)
  exact (k.2 r pos).mpr (m.1 t u v c k)

theorem path_ceilingD (complete : CompleteD K) (dim : 0 < d) (box : BoxBoundD S)
    (crit : CriticalD S p q r) (h : RunsD S p q γ) (m : MinimumD S γ s) : s ≤ r := by
  by_cases a : s ≤ r
  · exact a
  have := crit.nonneg
  have k (t) (l : 0 ≤ t) (b : t ≤ 1) : SafeMargin (InteriorD S) r (γ t) := by
    obtain ⟨c,w⟩ := clearance_existsD complete dim box (γ t)
    have := m.1 t l b c w
    exact (w.strict complete crit.nonneg).mpr (by grind)
  have w := (crit.strict complete crit.nonneg).mp ⟨γ,h.start,h.stop,k,h.cont⟩
  grind

end RN
