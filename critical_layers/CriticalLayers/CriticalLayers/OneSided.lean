import CriticalLayers.TargetMotion
import CriticalLayers.ClearanceField

/-! Independent component proof. No clearance selection, continuity of
the endpoint map, or deformation retraction is used here. -/
open Lean.Grind Std RN Unified
namespace CriticalLayers
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
variable {d : Nat}
open Unified.Filtration
variable {S T U : VecD K d → Prop} {W : CutsD K d} {p q x y : VecD K d}
variable {a b r s t u v e : K} {c : VecD K d → K}

theorem closed_into_limit (x : VecD K d) (h : SafeMargin S r x) : SafeOpenD S r x :=
  fun y m => h y (fun i => by have := m i; grind)

theorem strict_into_closed (x : VecD K d) (h : SafeMargin (InteriorD S) r x) :
    SafeMargin S r x := fun y m => (metricD K d).centre y S (h y m)

theorem from_higher (lt : s < r) (x : VecD K d) (h : SafeOpenD S r x) :
    SafeMargin (InteriorD S) s x := by
  intro y m
  exact ⟨r-s,by grind,fun z k => h z (fun i => by have := k i; have := m i; grind)⟩

theorem lower_margin (le : s ≤ r) (x : VecD K d) (h : SafeMargin S r x) :
    SafeMargin S s x := fun y k => h y (fun i => by have := k i; grind)

/-- Every point at an interior radius has a straight segment to a
surviving point at the right endpoint, even without boundedness. -/
theorem survivor (g : Gap W a b) (grid : OnGrid W S) (l : a < s) (k : s < b)
    (m : SafeMargin S s x) :
    SafeOpenD S b (motionD W s b x) ∧ PolyD (SafeMargin S s) x (motionD W s b x) := by
  have := g.nonneg
  have move (u : K) (lo : s ≤ u) (hi : u < b) : SafeMargin S u (motionD W s u x) :=
    (g.regular l lo hi).endpoints.closed grid (by grind) m
  have endpt : SafeOpenD S b (motionD W s b x) := by
    apply (safe_open_iff_lower (S:=S) (z:=motionD W s b x) (by grind : 0 < b)).mpr
    intro t _ h y near
    obtain ⟨z,hz,_,_⟩ := small (by grind : 0 < b-s) (by grind : 0 < b-t)
    let u := b-z/2
    have su : s ≤ u := by unfold u; grind
    have ub : u < b := by unfold u; grind
    have := motion_target_bound W s x (u:=u) (v:=b) (e:=b-u) (by grind) (by grind)
    apply move u su ub
    intro i
    have := this i
    have := near i
    have : t ≤ 2*u-b := by unfold u; grind
    grind
  refine ⟨endpt,.leg ?_⟩
  intro t nt kt
  have h := affine_boundsD (x:=s) (y:=b) (a:=s) (b:=b) nt kt
    (by grind) (by grind) (by grind) (by grind)
  have eq := motion_target_affine W s s b t x
  rw [motion_idD] at eq
  rw [← eq]
  by_cases strict : s+t*(b-s) < b
  · exact lower_margin h.1 _ (move _ h.1 strict)
  rw [show s+t*(b-s) = b by grind]
  exact (safe_open_iff_lower (by grind)).mp endpt s (by grind) k

theorem left_preserves (g : Gap W a r) (grid : OnGrid W S)
    (complete : CompleteD K) (box : BoxBoundD S) (l : a < s) (k : s < r) :
    Preserves (SafeMargin S s) (SafeOpenD S r) := by
  have := g.nonneg
  have pos : 0 < r := by grind
  have sub (t : K) (nt : 0 ≤ t) (tr : t < r) (x) (m : SafeOpenD S r x) :
      SafeMargin S t x := (safe_open_iff_lower pos).mp m t nt tr
  refine ⟨sub s (by grind) k,?_,?_⟩
  · intro p q hp hq path
    have arc := ((grid.closed_grid (by grind : 0 ≤ s)).component_poly path).arc
    apply lower_to_connectedD complete box pos
    intro t nt tr
    by_cases le : t ≤ s
    · exact arc.down le
    have z := (g.regular l (by grind : s ≤ t) tr).equivalence (closed_family grid)
    exact (z.fixed (by grind) (sub t nt tr _ hp) (sub t nt tr _ hq)).mp arc
  intro p sp
  obtain ⟨q,j⟩ := survivor g grid l k sp
  exact ⟨_,q,j.arc.same complete⟩

theorem right_preserves (g : Gap W r b) (grid : OnGrid W S)
    (complete : CompleteD K) (l : r < t) (k : t < b) :
    Preserves (SafeMargin (InteriorD S) r) (SafeMargin S t) := by
  have n := g.nonneg
  refine ⟨fun x m => from_higher l x (closed_into_limit _ m),?_,?_⟩
  · intro p q hp hq path
    have arc := ((grid.strict_grid n).component_poly path).arc
    obtain ⟨s,rs,j⟩ := (arc_thickening_iffD complete n).mp arc
    by_cases le : t ≤ s
    · exact (j.down le).same complete
    have z := (g.regular rs (by grind : s ≤ t) k).equivalence (closed_family grid)
    exact ((z.fixed (by grind) hp hq).mp j).same complete
  intro p m
  obtain ⟨s,rs,j⟩ := (margin_unionD complete n).mp m
  by_cases le : t ≤ s
  · exact ⟨p,lower_margin le _ j,(PolyD.point m).arc.same complete⟩
  have z := (g.regular rs (by grind : s ≤ t) k).equivalence (closed_family grid)
  obtain ⟨q,v,h⟩ := z.meets (by grind) j
  exact ⟨q,v,(h.mono (fun x y => from_higher rs x (closed_into_limit _ y))).same complete⟩

theorem gap_preserves (g : Gap W a b) (grid : OnGrid W S) (complete : CompleteD K)
    (box : BoxBoundD S) : Preserves (SafeMargin (InteriorD S) a) (SafeOpenD S b) := by
  have := g.lt
  exact (right_preserves g grid complete (by grind : a < (a+b)/2) (by grind)).comp
    (left_preserves g grid complete box (by grind) (by grind))

theorem critical_diagram (g : Gap W a r) (h : Gap W r b) (grid : OnGrid W S)
    (complete : CompleteD K) (box : BoxBoundD S)
    (l : a < s) (m : s < r) (n : r < t) (k : t < b) :
    Preserves (SafeMargin (InteriorD S) r) (SafeMargin S t) ∧
    (∀ x, SafeMargin (InteriorD S) r x → SafeMargin S r x) ∧
    (∀ x, SafeMargin S r x → SafeOpenD S r x) ∧
    Preserves (SafeMargin S s) (SafeOpenD S r) :=
  ⟨right_preserves h grid complete n k,strict_into_closed,closed_into_limit,
    left_preserves g grid complete box l m⟩

theorem nearby_right (W : CutsD K d) (n : 0 ≤ r) : ∃ b, Gap W r b := by
  obtain ⟨e,he,sep⟩ := cut_gapD (rawGapsD W) r
  refine ⟨r+e,n,by grind,?_⟩
  intro i x hx y hy _
  have := sep _ (raw_gap_memD.mpr ⟨i,x,hx,y,hy,rfl⟩)
  grind

theorem nearby_both (W : CutsD K d) (pos : 0 < r) : ∃ a b, Gap W a r ∧ Gap W r b := by
  obtain ⟨b,h⟩ := nearby_right W (by grind : 0 ≤ r)
  obtain ⟨e,he,sep⟩ := cut_gapD (rawGapsD W) r
  obtain ⟨z,hz,_,_⟩ := small he pos
  refine ⟨r-z,b,⟨by grind,by grind,?_⟩,h⟩
  intro i x hx y hy _
  have := sep _ (raw_gap_memD.mpr ⟨i,x,hx,y,hy,rfl⟩)
  grind

end CriticalLayers
