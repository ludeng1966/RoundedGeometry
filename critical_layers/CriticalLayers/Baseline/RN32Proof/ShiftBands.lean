import RN32Proof.Samples

open Lean.Grind Std
namespace RN
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
variable {d : Nat} {S : VecD K d → Prop} {p q : VecD K d}
variable {W : CutsD K d} {w : List K} {x y z : K}
variable {s r : K}

def slideD (w : List K) (r : K) := w.map (· - r) ++ w.map (· + r)
def shiftedD (W : CutsD K d) (r : K) : CutsD K d := fun i => slideD (W i) r

/-- The inward-facing weak inequalities that suffice to transport an open
disturbance test. This allows equality of two target cuts. -/
def PassBandD (w : List K) (s r x z : K) :=
  ∀ a ∈ w, (x+s ≤ a → z+r ≤ a) ∧ (a ≤ x-s → a ≤ z-r)
def PassD (W : CutsD K d) (s r : K) (p q : VecD K d) :=
  ∀ i, PassBandD (W i) s r (p i) (q i)

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] in
theorem slide_memD (a : K) (ha : a ∈ w) (s : K) :
    a-s ∈ slideD w s ∧ a+s ∈ slideD w s :=
  ⟨List.mem_append.mpr (.inl (List.mem_map.mpr ⟨a,ha,rfl⟩)),
   List.mem_append.mpr (.inr (List.mem_map.mpr ⟨a,ha,rfl⟩))⟩

theorem pass_pullD (hs : 0 < s) (h : PassBandD w s r x z)
    (yl : z-r < y) (yu : y < z+r) :
    ∃ v, x-s < v ∧ v < x+s ∧ SameBand w y v := by
  by_cases low : y ≤ x-s
  · obtain ⟨e,he,g⟩ := cut_gapD w (x-s)
    obtain ⟨δ,pos,le,ls⟩ : ∃ δ, 0 < δ ∧ δ ≤ e ∧ δ ≤ s := by
      by_cases t : e ≤ s
      · exact ⟨e,by grind⟩
      · exact ⟨s,by grind⟩
    refine ⟨x-s+δ/2,by grind,by grind,?_⟩
    intro a ha
    have := (h a ha).2
    have := g a ha
    grind
  by_cases high : x+s ≤ y
  · obtain ⟨e,he,g⟩ := cut_gapD w (x+s)
    obtain ⟨δ,pos,le,ls⟩ : ∃ δ, 0 < δ ∧ δ ≤ e ∧ δ ≤ s := by
      by_cases t : e ≤ s
      · exact ⟨e,by grind⟩
      · exact ⟨s,by grind⟩
    refine ⟨x+s-δ/2,by grind,by grind,?_⟩
    intro a ha
    have := (h a ha).1
    have := g a ha
    grind
  exact ⟨y,by grind,by grind,fun _ _ => ⟨Iff.rfl,Iff.rfl⟩⟩

theorem OnGrid.pass_open (g : OnGrid W S) (hs : 0 < s) (h : PassD W s r p q)
    (k : SafeOpenD S s p) : SafeOpenD S r q := by
  intro y hy
  have ex := fun i => pass_pullD hs (h i) (hy i).1 (hy i).2
  let v := fun i => Classical.choose (ex i)
  have a := fun i => Classical.choose_spec (ex i)
  have c : SameCellD W y v := fun i => (a i).2.2
  exact g v y c.symm (k v (fun i => ⟨(a i).1,(a i).2.1⟩))

theorem OnGrid.open_grid (g : OnGrid W S) (hs : 0 < s) :
    OnGrid (shiftedD W s) (SafeOpenD S s) := by
  intro p q h
  apply g.pass_open hs
  intro i a ha
  have := h i _ (slide_memD _ ha s).1
  have := h i _ (slide_memD _ ha s).2
  grind

theorem closed_pullD (hs : 0 ≤ s) (h : SameBand (slideD w s) x z)
    (yl : z-s ≤ y) (yu : y ≤ z+s) :
    ∃ v, x-s ≤ v ∧ v ≤ x+s ∧ SameBand w y v := by
  by_cases low : y < x-s
  · refine ⟨x-s,by grind,by grind,?_⟩
    intro a ha
    have := h _ (slide_memD _ ha s).2
    grind
  by_cases high : x+s < y
  · refine ⟨x+s,by grind,by grind,?_⟩
    intro a ha
    have := h _ (slide_memD _ ha s).1
    grind
  exact ⟨y,by grind,by grind,fun _ _ => ⟨Iff.rfl,Iff.rfl⟩⟩

theorem OnGrid.closed_grid (g : OnGrid W S) (hs : 0 ≤ s) :
    OnGrid (shiftedD W s) (SafeMargin S s) := by
  intro p q h k y hy
  have ex := fun i => closed_pullD (w:=W i) hs (h i) (hy i).1 (hy i).2
  let v := fun i => Classical.choose (ex i)
  have a := fun i => Classical.choose_spec (ex i)
  have c : SameCellD W y v := fun i => (a i).2.2
  exact g v y c.symm (k v (fun i => ⟨(a i).1,(a i).2.1⟩))

theorem OnGrid.interior_iff (g : OnGrid W S) :
    InteriorD S p ↔ ∀ q, IncidentD W p q → S q := by
  constructor
  · rintro ⟨r,hr,sub⟩ q face
    obtain ⟨e,he,c⟩ := line_continuousD p q 0 r hr
    obtain ⟨t,lo,hi,te⟩ : ∃ t : K, 0 < t ∧ t ≤ 1 ∧ t < e := by
      by_cases h : 1 < e
      · exact ⟨1,by grind⟩
      · exact ⟨e/2,by grind⟩
    have near := c t (by grind) (by grind)
    rw [show affineD p q 0 = p by funext i; unfold affineD; grind] at near
    exact g _ _ (face.line lo hi).symm (sub _ near)
  intro h
  obtain ⟨e,he,k⟩ := cell_nearD W p
  exact ⟨e,he,fun q hq => h q (k q hq)⟩

theorem OnGrid.interior (g : OnGrid W S) : OnGrid W (InteriorD S) := by
  intro p q c h
  exact g.interior_iff.mpr fun y f => g.interior_iff.mp h y
    (f.replace c.symm (SameCellD.refl W y))

theorem OnGrid.strict_grid (g : OnGrid W S) (hs : 0 ≤ s) :
    OnGrid (shiftedD W s) (SafeMargin (InteriorD S) s) := g.interior.closed_grid hs

/-- The three statements of the common witness theorem. The path in the
last statement is built inside a single predicate quantifying over all s. -/
def AllLowerD (S : VecD K d → Prop) (r : K) (z : VecD K d) :=
  ∀ s, 0 ≤ s → s < r → SafeMargin S s z

theorem limit_triangleD (complete : CompleteD K) (g : OnGrid W S) (box : BoxBoundD S)
    (pos : 0 < r) :
    (LowerPathsD S p q r ↔ SameComponentD (SafeOpenD S r) p q) ∧
    (SameComponentD (SafeOpenD S r) p q ↔ PolyD (AllLowerD S r) p q) := by
  have h := (g.open_grid pos).connected_iff_poly (p:=p) (q:=q) complete
  have eq : AllLowerD S r = SafeOpenD S r :=
    funext fun _ => propext (safe_open_iff_lower pos).symm
  rw [eq]
  exact ⟨⟨lower_to_connectedD complete box pos,
    fun c _ a b => (common_path_lower pos (h.mp c) _ a b).arc⟩,h⟩

end RN
