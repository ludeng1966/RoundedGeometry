import RN32Proof.PathMinimum
open Lean.Grind Std
namespace RN
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
variable {d : Nat} {S : VecD K d → Prop} {p q : VecD K d}
variable {W : CutsD K d} {w : List K} {x y z : K}
variable {a b c r s t : K} {γ : K → VecD K d}

/-- A limiting path realizes its minimum at the optimal value. This
also applies to the common rational polygon when the data are rational. -/
theorem minimum_at_limitD (complete : CompleteD K) (dim : 0 < d) (box : BoxBoundD S)
    (crit : CriticalD S p q r) (pos : 0 < r) (h : RunsD (AllLowerD S r) p q γ) :
    RunsD S p q γ ∧ MinimumD S γ r := by
  have safe (t) (l : 0 ≤ t) (b : t ≤ 1) : SafeOpenD S r (γ t) :=
    (safe_open_iff_lower pos).mpr (h.valid t l b)
  have path : RunsD S p q γ :=
    ⟨h.start,h.stop,fun t l b => safe t l b _ (fun _ => by grind),h.cont⟩
  obtain ⟨s,m⟩ := path_minD complete dim box path
  have := path_ceilingD complete dim box crit path m
  obtain ⟨t,l,b,z⟩ := m.2
  have := (z.2 r pos).mp (safe t l b)
  exact ⟨path,by rwa [show r=s by grind]⟩

/-- The maximum is over all continuous paths in S. The displayed minimum
is never interpreted as an unattained infimum, even on an open safe set. -/
theorem bottleneckD (complete : CompleteD K) (dim : 0 < d) (g : OnGrid W S) (box : BoxBoundD S)
    (crit : CriticalD S p q r) (pos : 0 < r) :
    (∀ γ, RunsD S p q γ → ∃ s, MinimumD S γ s ∧ s ≤ r) ∧
    (∃ γ, RunsD S p q γ ∧ MinimumD S γ r) ∧ PolyD (AllLowerD S r) p q := by
  obtain ⟨a,b⟩ := limit_triangleD (p:=p) (q:=q) complete g box pos
  have c := b.mp (a.mp crit.below)
  obtain ⟨γ,l,m,u,v⟩ := c.arc
  refine ⟨?_,⟨γ,minimum_at_limitD complete dim box crit pos ⟨l,m,u,v⟩⟩,c⟩
  intro f h
  obtain ⟨s,t⟩ := path_minD complete dim box h
  exact ⟨s,t,path_ceilingD complete dim box crit h t⟩

/-- Equality at every bottleneck time is tested against the actual
unsafe set, without replacing it by its closure. -/
theorem attained_iff_no_contactD (complete : CompleteD K) (dim : 0 < d) (box : BoxBoundD S)
    (crit : CriticalD S p q r) (pos : 0 < r) :
    ArcD (SafeMargin S r) p q ↔ ∃ γ, RunsD S p q γ ∧ MinimumD S γ r ∧
      ∀ t, 0 ≤ t → t ≤ 1 → ClearanceD S (γ t) r → ¬ NearestBadD S (γ t) r := by
  constructor
  · rintro ⟨g,l,h,s,m⟩
    have v : RunsD (AllLowerD S r) p q g := ⟨l,h,fun t a b _ _ _ y z =>
      s t a b y (fun i => by have := z i; grind),m⟩
    have z := minimum_at_limitD complete dim box crit pos v
    exact ⟨g,z.1,z.2,fun t a b c => c.contact.mp (s t a b)⟩
  rintro ⟨g,path,k,v⟩
  refine ⟨g,path.start,path.stop,?_,path.cont⟩
  intro t l h
  obtain ⟨c,m⟩ := clearance_existsD complete dim box (g t)
  apply (m.closed crit.nonneg).mpr
  exact ⟨k.1 t l h _ m,by rintro rfl; exact v t l h m⟩

end RN
