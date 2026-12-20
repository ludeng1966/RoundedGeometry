import RN32Proof.WallMotion

open Lean.Grind Std
namespace RN
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
variable {d : Nat} {S : VecD K d → Prop} {p q : VecD K d}
variable {W : CutsD K d} {w : List K} {x y z : K}
variable {s t r c : K}

theorem safe_zeroD : SafeMargin S (0:K) = S := by
  funext x
  apply propext
  refine ⟨fun k => k x (fun i => by grind),?_⟩
  intro h y hy
  rwa [show y = x from funext fun i => by have := hy i; grind]

theorem ArcD.down (h : ArcD (SafeMargin S t) p q) (le : s ≤ t) : ArcD (SafeMargin S s) p q :=
  h.mono (fun _ k y hy => k y (fun i => by have := hy i; grind))

/-- A nonempty radius spectrum, with lower feasibility and an upper bound.
There is deliberately no assertion that the bound itself is feasible. -/
structure CriticalD (S : VecD K d → Prop) (p q : VecD K d) (r : K) : Prop where
  zero : ArcD S p q
  nonneg : 0 ≤ r
  below : LowerPathsD S p q r
  upper : ∀ t, 0 ≤ t → ArcD (SafeMargin S t) p q → t ≤ r

theorem critical_existsD (complete : CompleteD K) (dim : 0 < d) (box : BoxBoundD S)
    (start : ArcD S p q) : ∃ r, CriticalD S p q r := by
  let A := fun r => 0 ≤ r ∧ ArcD (SafeMargin S r) p q
  have zero : A 0 := ⟨by grind,by rwa [safe_zeroD]⟩
  obtain ⟨a,b,sub⟩ := box
  let i : Fin d := ⟨0,dim⟩
  have bound : ∀ r, A r → r ≤ b i-p i := by
    rintro r ⟨nr,w⟩
    have h := sub _ (w.ends.1 (fun j => p j + r) (fun j => by grind)) i
    grind
  obtain ⟨r,u,least⟩ := complete A ⟨0,zero⟩ ⟨_,bound⟩
  refine ⟨r,start,u 0 zero,?_,fun v hv h => u v ⟨hv,h⟩⟩
  intro t ht tr
  apply Classical.byContradiction
  intro fail
  have := least t (by
    rintro v ⟨n,w⟩
    by_cases k : v ≤ t
    · exact k
    exact False.elim (fail (w.down (by grind))))
  grind

theorem CriticalD.strict (h : CriticalD S p q r) (complete : CompleteD K) (ht : 0 ≤ t) :
    ArcD (SafeMargin (InteriorD S) t) p q ↔ t < r := by
  rw [arc_thickening_iffD complete ht]
  constructor
  · rintro ⟨s,ts,k⟩
    have := h.upper _ (by grind) k
    grind
  intro lt
  exact ⟨(t+r)/2,by grind,h.below _ (by grind) (by grind)⟩

theorem CriticalD.limit (h : CriticalD S p q r) (complete : CompleteD K)
    (g : OnGrid W S) (box : BoxBoundD S) (ht : 0 < t) :
    ArcD (SafeOpenD S t) p q ↔ t ≤ r := by
  constructor
  · intro w
    by_cases k : t ≤ r
    · exact k
    have n := h.nonneg
    have y : 0 ≤ (r+t)/2 := by grind
    have z : (r+t)/2 < t := by grind
    have := h.upper _ y (w.mono (fun _ a => (safe_open_iff_lower ht).mp a _ y z))
    grind
  intro le
  exact ((g.open_grid ht).component_poly (lower_to_connectedD complete box ht
    (fun s ns st => h.below s ns (by grind)))).arc

theorem CriticalD.unique (h : CriticalD S p q r) (k : CriticalD S p q t) : r = t := by
  have m := h.nonneg
  have n := k.nonneg
  by_cases lt : r < t
  · have := h.upper _ (by grind) (k.below ((r+t)/2) (by grind) (by grind)); grind
  by_cases gt : t < r
  · have := k.upper _ (by grind) (h.below ((r+t)/2) (by grind) (by grind)); grind
  grind

/-- Infimum of the maximum-norm distance to the complement. A nonnegative
c is the distance iff every positive open cube avoids the complement
exactly up to and including c. No nearest point is assumed. -/
def ClearanceD (S : VecD K d → Prop) (p : VecD K d) (c : K) :=
  0 ≤ c ∧ ∀ t, 0 < t → (SafeOpenD S t p ↔ t ≤ c)

theorem ClearanceD.interpret (h : ClearanceD S p c) :
    (∀ y, ¬ S y → ∀ t, 0 ≤ t → ClosedBallD p t y → c ≤ t) ∧
    (∀ t, c < t → ∃ y, ¬ S y ∧ BallD p t y) := by
  have n := h.1
  constructor
  · intro y miss t nt near
    by_cases l : c ≤ t
    · exact l
    exact False.elim (miss (((h.2 c (by grind)).mpr (by grind)) y
      (fun i => by have := near i; grind)))
  intro t lt
  apply Classical.byContradiction
  intro no
  have k : SafeOpenD S t p :=
    fun y near => Classical.byContradiction fun bad => no ⟨y,bad,near⟩
  have := (h.2 t (by grind)).mp k
  grind

theorem ClearanceD.strict (h : ClearanceD S p c) (complete : CompleteD K) (ht : 0 ≤ t) :
    SafeMargin (InteriorD S) t p ↔ t < c := by
  constructor
  · intro k
    obtain ⟨e,he,b⟩ := expandMargin complete ht k
    have op : SafeOpenD S (t+e) p := fun y hy => b y (fun i => by have := hy i; grind)
    have := (h.2 (t+e) (by grind)).mp op
    grind
  intro l y hy
  have op := (h.2 c (by grind)).mpr (by grind)
  exact ⟨c-t,by grind,fun z hz => op z (fun i => by have := hy i; have := hz i; grind)⟩

theorem clearance_existsD (complete : CompleteD K) (dim : 0 < d) (box : BoxBoundD S)
    (p : VecD K d) : ∃ c, ClearanceD S p c := by
  by_cases hp : S p
  · obtain ⟨r,h⟩ := critical_existsD complete dim box (PolyD.point hp).arc
    refine ⟨r,h.nonneg,?_⟩
    intro t ht
    rw [safe_open_iff_lower ht]
    constructor
    · intro w
      by_cases k : t ≤ r
      · exact k
      have n := h.nonneg
      have := h.upper _ (by grind) (PolyD.point (w ((r+t)/2) (by grind) (by grind))).arc
      grind
    exact fun k s ns st => (h.below _ ns (by grind)).ends.1
  refine ⟨0,by grind,?_⟩
  intro t ht
  exact ⟨fun h => False.elim (hp (h _ (fun i => by grind))),fun _ => by grind⟩

theorem CriticalD.pin_bound (h : CriticalD S p q r) (a : ClearanceD S p c) : r ≤ c := by
  by_cases l : 0 < r
  · exact (a.2 r l).mp ((safe_open_iff_lower l).mpr (fun t nt tr => (h.below t nt tr).ends.1))
  have := a.1
  grind

theorem CriticalD.rev (h : CriticalD S p q r) : CriticalD S q p r :=
  ⟨h.zero.rev,h.nonneg,fun _ a b => (h.below _ a b).rev,fun t nt k => h.upper t nt k.rev⟩

theorem ClearanceD.unique (h : ClearanceD S p r) (k : ClearanceD S p t) : r = t := by
  have m := h.1
  have n := k.1
  by_cases lt : r < t
  · have := (h.2 t (by grind)).mp ((k.2 t (by grind)).mpr (by grind)); grind
  by_cases gt : t < r
  · have := (k.2 r (by grind)).mp ((h.2 r (by grind)).mpr (by grind)); grind
  grind

end RN
