import CriticalLayers.Interiors

/-! Complete localization of information loss for a common input
diagram. Singletons refer to the *clipped rank cell*, not to a
subdivision artificially inserted by a later algorithm. -/
open Lean.Grind Std RN Unified
namespace CriticalLayers
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
variable {d : Nat}
open Unified.Filtration
variable {S T U : VecD K d → Prop} {W : CutsD K d} {p q x y : VecD K d}
variable {a b r s t u v e : K} {c : VecD K d → K}
open Wiring
namespace Clipping
variable {g h : Diagram d} {i : Fin d} {j : Int} {v : VecD Int d}

structure Common (g h : Diagram d) : Prop where
  format : g.input = h.input
  lower : g.lo = h.lo
  upper : g.hi = h.hi

def Slot (g : Diagram d) (i : Fin d) (j : Int) (t : K) :=
  (ratLineD (g.lo i) ≤ t ∧ t ≤ ratLineD (g.hi i)) ∧
    Frame.Rounds (unitOf K (g.input i)) (g.input i) t j

def Cell (g : Diagram d) (v : VecD Int d) (x : VecD K d) := ∀ i, Slot g i (v i) (x i)

def Thin (g : Diagram d) (x : VecD K d) :=
  ∃ v, Cell g v x ∧ ∃ i, ∀ t, Slot g i (v i) t → t = x i

def Face (g : Diagram d) (x : VecD K d) :=
  InsideBoxD (embedPointD g.lo) (embedPointD g.hi) x ∧
    ∃ i, x i = ratLineD (g.lo i) ∨ x i = ratLineD (g.hi i)

def Diff {α : Type} (S T : α → Prop) (x : α) := (S x ∧ ¬T x) ∨ (T x ∧ ¬S x)

theorem Common.symm (a : Common g h) : Common h g :=
  ⟨a.format.symm,a.lower.symm,a.upper.symm⟩

omit [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] in
theorem Common.slot (a : Common g h) : Slot g i j t ↔ Slot h i j t := by
  rw [Slot,Slot,a.lower,a.upper,a.format]

omit [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] in
theorem Common.cell (a : Common g h) : Cell g v x ↔ Cell h v x :=
  forall_congr' fun _ => a.slot

omit [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] in
theorem Common.thin (a : Common g h) : Thin g x ↔ Thin h x := by
  simp only [Thin,a.cell,a.slot]

omit [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] in
theorem region_cell (g : Diagram d) (x : VecD K d) :
    g.Region x ↔ ∃ v, Cell g v x ∧ g.accept v = true := by
  constructor
  · rintro ⟨box,v,f,a⟩
    exact ⟨v,fun i => ⟨box i,f i⟩,a⟩
  rintro ⟨v,h,a⟩
  exact ⟨fun i => (h i).1,v,fun i => (h i).2,a⟩

theorem Cell.test (m : Cell g v x) : g.Region x ↔ g.accept v = true := by
  rw [region_cell]
  constructor
  · rintro ⟨w,h,p⟩
    have eq : w = v := funext fun i =>
      RealAxis.unique (unit_pos _) (h i).2.2 (m i).2.2
    rwa [← eq]
  exact fun a => ⟨v,m,a⟩

theorem slot_singleton (m : Slot g i j t) (one : ∀ z, Slot g i j z → z = t) :
    t = ratLineD (g.lo i) ∨ t = ratLineD (g.hi i) := by
  obtain ⟨box,fin,l,h⟩ := m
  let F := g.input i
  let a := RealAxis.wall (unitOf K F) F (j-1)
  let b := RealAxis.wall (unitOf K F) F j
  have sep : a < b := RealAxis.skips (unit_pos F) F (by omega)
  change a < t ∨ a=t ∧ _ at l
  change t < b ∨ t=b ∧ _ at h
  apply Classical.byContradiction
  intro no
  by_cases k : t < b
  · obtain ⟨z,hz,_,_⟩ := small (by grind : 0 < b-t)
      (by grind : 0 < ratLineD (g.hi i)-t)
    have eq := one (t+z/2) ⟨by grind,fin,.inl (show a < _ by grind),.inl (show _ < b by grind)⟩
    grind
  obtain ⟨z,hz,_,_⟩ := small (by grind : 0 < t-a)
    (by grind : 0 < t-ratLineD (g.lo i))
  have eq := one (t-z/2) ⟨by grind,fin,.inl (show a < _ by grind),.inl (show _ < b by grind)⟩
  grind

theorem thin_face (m : Thin g x) : Face g x := by
  obtain ⟨v,cell,i,one⟩ := m
  exact ⟨fun i => (cell i).1,i,slot_singleton (cell i) one⟩

theorem interior_avoids_face (m : InteriorD g.Region x) : ¬ Face g x := by
  obtain ⟨r,p,u⟩ := m
  rintro ⟨_,i,w⟩
  have a := (u (fun k => x k-r/2) (fun _ => by grind)).1 i
  have b := (u (fun k => x k+r/2) (fun _ => by grind)).1 i
  grind

theorem slot_middle (hx : Slot g i j s) (hy : Slot g i j t) (ne : t ≠ s) :
    ∃ e, 0 < e ∧ ∀ u, (s+t)/2-e < u → u < (s+t)/2+e → Slot g i j u := by
  obtain ⟨a,fin,hx⟩ := hx
  obtain ⟨b,_,hy⟩ := hy
  unfold RealAxis.Cell at hx hy
  by_cases lt : s < t
  · refine ⟨(t-s)/2,by grind,?_⟩
    intro u _ _; exact ⟨by grind,fin,.inl (by grind),.inl (by grind)⟩
  refine ⟨(s-t)/2,by grind,?_⟩
  intro u _ _; exact ⟨by grind,fin,.inl (by grind),.inl (by grind)⟩

theorem wide_cell (m : Cell g v x) (wide : ¬ Thin g x) :
    ∃ z : VecD K d, InteriorD (Cell g v) z := by
  have ex (i : Fin d) : ∃ t, Slot g i (v i) t ∧ t ≠ x i :=
    Classical.byContradiction fun no => wide ⟨v,m,i,fun t h =>
      Classical.byContradiction (fun ne => no ⟨t,h,ne⟩)⟩
  let y := fun i => Classical.choose (ex i)
  have ok (i) : Slot g i (v i) (y i) ∧ y i ≠ x i := Classical.choose_spec (ex i)
  have rad (i) := slot_middle (m i) (ok i).1 (ok i).2
  let e := fun i => Classical.choose (rad i)
  have w (i) := Classical.choose_spec (rad i)
  obtain ⟨δ,p,c⟩ := finite_radius e (fun i => (w i).1)
  refine ⟨fun i => (x i+y i)/2,δ,p,?_⟩
  intro z h i
  have := c i
  have := h i
  unfold e at *
  exact (w i).2 _ (by grind) (by grind)

theorem must_be_thin (a : Common g h) (eq : InteriorD (g.Region (K:=K)) = InteriorD h.Region)
    (m : g.Region x) (no : ¬ h.Region x) : Thin g x := by
  obtain ⟨v,cell,ok⟩ := (region_cell _ _).mp m
  apply Classical.byContradiction
  intro wide
  obtain ⟨z,r,p,u⟩ := wide_cell cell wide
  have inG : InteriorD g.Region z := ⟨r,p,fun y n => (u y n).test.mpr ok⟩
  rw [eq] at inG
  have zc := a.cell.mp (u z (fun _ => by grind))
  exact no ((a.cell.mp cell).test.mpr (zc.test.mp (interior_in inG)))

theorem interior_iff_thin_cells (a : Common g h) :
    InteriorD (g.Region (K:=K)) = InteriorD h.Region ↔
      ∀ x : VecD K d, Diff g.Region h.Region x → Thin g x := by
  constructor
  · rintro eq x (⟨m,n⟩|⟨m,n⟩)
    · exact must_be_thin a eq m n
    exact a.thin.mpr (must_be_thin a.symm eq.symm m n)
  intro f
  apply same_interior
  · intro x m
    exact Classical.byContradiction fun n => interior_avoids_face m
      (thin_face (f x (.inl ⟨interior_in m,n⟩)))
  intro x m
  exact Classical.byContradiction fun n => interior_avoids_face m
    (thin_face (a.thin.mp (f x (.inr ⟨interior_in m,n⟩))))

theorem distance_iff_thin_cells (a : Common g h) (complete : CompleteD K)
    {c' : VecD K d → K} (f : FieldOf g.Region c) (f' : FieldOf h.Region c') :
    c = c' ↔ ∀ x : VecD K d, Diff g.Region h.Region x → Thin g x :=
  (distance_iff_interior complete f f').trans (interior_iff_thin_cells a)

theorem no_clipping_loss (a : Common g h) (none : ∀ x : VecD K d, ¬ Thin g x)
    (eq : InteriorD (g.Region (K:=K)) = InteriorD h.Region) :
    g.Region (K:=K) = h.Region := by
  have z := (interior_iff_thin_cells a).mp eq
  funext x
  have := fun m => none x (z x m)
  unfold Diff at this
  exact propext (by grind)

theorem different_cube_touches_face (a : Common g h)
    (eq : InteriorD (g.Region (K:=K)) = InteriorD h.Region)
    (diff : Diff (SafeMargin g.Region r) (SafeMargin h.Region r) x) :
    SafeMargin (InsideBoxD (embedPointD g.lo) (embedPointD g.hi)) r x ∧
    ∃ y, ClosedBallD x r y ∧ Thin g y ∧ Face g y ∧ Diff g.Region h.Region y := by
  constructor
  · intro y k
    rcases diff with ⟨m,_⟩|⟨m,_⟩
    · exact (m y k).1
    rw [a.lower,a.upper]
    exact (m y k).1
  have ex : ∃ y, ClosedBallD x r y ∧ Diff g.Region h.Region y := by
    apply Classical.byContradiction
    intro no
    rcases diff with ⟨m,n⟩|⟨m,n⟩
    · exact n (fun y k => Classical.byContradiction fun v => no ⟨y,k,.inl ⟨m y k,v⟩⟩)
    exact n (fun y k => Classical.byContradiction fun v => no ⟨y,k,.inr ⟨m y k,v⟩⟩)
  obtain ⟨y,k,d⟩ := ex
  have thin := (interior_iff_thin_cells a).mp eq y d
  exact ⟨y,k,thin,thin_face thin,d⟩

end Clipping
end CriticalLayers
