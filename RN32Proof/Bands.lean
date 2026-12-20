import GeometryCore.Arcs
import RN32Proof.Endpoint

open Lean.Grind Std
namespace RN
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
variable {d : Nat} {S : VecD K d → Prop} {p q : VecD K d}

/-- Finite coordinate cuts. Lists may be unsorted and contain repeated cuts. -/
abbrev CutsD (K : Type) (d : Nat) := Fin d → List K

def SameBand (w : List K) (x y : K) :=
  ∀ a ∈ w, (x ≤ a ↔ y ≤ a) ∧ (a ≤ x ↔ a ≤ y)

/-- A point in the closure of the band containing y. -/
def IncidentBand (w : List K) (x y : K) :=
  ∀ a ∈ w, (y ≤ a → x ≤ a) ∧ (a ≤ y → a ≤ x)

def SameCellD (W : CutsD K d) (p q : VecD K d) := ∀ i, SameBand (W i) (p i) (q i)
def IncidentD (W : CutsD K d) (p q : VecD K d) := ∀ i, IncidentBand (W i) (p i) (q i)

def OnGrid (W : CutsD K d) (S : VecD K d → Prop) :=
  ∀ p q, SameCellD W p q → S p → S q

variable {W : CutsD K d} {w : List K} {x y z : K}

omit [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K] in
theorem SameCellD.symm (c : SameCellD W p q) : SameCellD W q p := by
  intro i a ha
  exact ⟨(c i a ha).1.symm,(c i a ha).2.symm⟩

omit [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K] in
theorem SameCellD.refl (W : CutsD K d) (p : VecD K d) : SameCellD W p p :=
  fun _ _ _ => ⟨Iff.rfl,Iff.rfl⟩

omit [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K] in
theorem SameCellD.incident (c : SameCellD W p q) : IncidentD W p q :=
  fun i a h => ⟨(c i a h).1.mpr,(c i a h).2.mpr⟩

omit [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K] in
theorem IncidentD.replace {u v : VecD K d} (h : IncidentD W p q)
    (c : SameCellD W p u) (e : SameCellD W q v) : IncidentD W u v :=
  fun i a l => ⟨fun y => (c i a l).1.mp ((h i a l).1 ((e i a l).1.mpr y)),
    fun y => (c i a l).2.mp ((h i a l).2 ((e i a l).2.mpr y))⟩

/-- Strict comparisons at a point persist locally, even at multiple ties. -/
theorem cut_gapD (w : List K) (x : K) :
    ∃ e : K, 0 < e ∧ ∀ a ∈ w, (a < x → a ≤ x-e) ∧ (x < a → x+e ≤ a) := by
  induction w with
  | nil => exact ⟨1,by grind,by simp⟩
  | cons a w ih =>
    obtain ⟨e,he,h⟩ := ih
    obtain ⟨δ,hδ,le,l,u⟩ : ∃ δ, 0 < δ ∧ δ ≤ e ∧ (a < x → a ≤ x-δ) ∧ (x < a → x+δ ≤ a) := by
      by_cases low : x-e < a ∧ a < x
      · exact ⟨x-a,by grind⟩
      by_cases up : x < a ∧ a < x+e
      · exact ⟨a-x,by grind⟩
      exact ⟨e,by grind⟩
    refine ⟨δ,hδ,?_⟩
    intro b hb
    rcases List.mem_cons.mp hb with rfl|hb
    · exact ⟨l,u⟩
    · have := h b hb; grind

theorem cell_nearD (W : CutsD K d) (p : VecD K d) :
    ∃ e : K, 0 < e ∧ ∀ q, BallD p e q → IncidentD W p q := by
  have ex := fun i => cut_gapD (W i) (p i)
  let r := fun i => Classical.choose (ex i)
  have h := fun i => Classical.choose_spec (ex i)
  obtain ⟨e,he,le⟩ := finite_radius r (fun i => (h i).1)
  refine ⟨e,he,?_⟩
  intro q near i a ha
  have := near i
  have := (h i).2 a ha
  have := le i
  unfold r at *
  grind

theorem affine_boundsD {a b t : K} (lo : 0 ≤ t) (hi : t ≤ 1)
    (l : a ≤ x) (l' : a ≤ y) (u : x ≤ b) (u' : y ≤ b) :
    a ≤ x+t*(y-x) ∧ x+t*(y-x) ≤ b := by
  have A := OrderedRing.mul_nonneg (show 0 ≤ 1-t by grind) (show 0 ≤ x-a by grind)
  have B := OrderedRing.mul_nonneg lo (show 0 ≤ y-a by grind)
  have C := OrderedRing.mul_nonneg (show 0 ≤ 1-t by grind) (show 0 ≤ b-x by grind)
  have D := OrderedRing.mul_nonneg lo (show 0 ≤ b-y by grind)
  rw [show (1-t)*(x-a) = x-a-t*x+t*a by grind] at A
  rw [show (1-t)*(b-x) = b-x-t*b+t*x by grind] at C
  rw [mulSubD] at B D ⊢
  grind

theorem betweenD {t : K} (lo : 0 < t) (hi : t ≤ 1) :
    (x ≤ y ∧ x ≤ x+t*(y-x) ∧ x+t*(y-x) ≤ y ∧ (x < y → x < x+t*(y-x))) ∨
    (y < x ∧ y ≤ x+t*(y-x) ∧ x+t*(y-x) < x) := by
  by_cases l : x ≤ y
  · have u := affine_boundsD (x:=x) (y:=y) (by show 0 ≤ t; grind) hi (by show x ≤ x; grind)
      l l (by grind)
    refine .inl ⟨l,u.1,u.2,?_⟩
    intro ly
    have := OrderedRing.mul_pos lo (show 0 < y-x by grind)
    grind
  have u := affine_boundsD (x:=x) (y:=y) (by show 0 ≤ t; grind) hi (by show y ≤ x; grind)
    (by grind) (by show x ≤ x; grind) (by grind)
  have := OrderedRing.mul_pos lo (show 0 < x-y by grind)
  rw [show t*(x-y) = -(t*(y-x)) by grind] at this
  exact .inr ⟨by grind,u.1,by grind⟩

theorem IncidentD.line (h : IncidentD W p q) {t : K} (lo : 0 < t) (hi : t ≤ 1) :
    SameCellD W q (affineD p q t) := by
  intro i a ha
  have := h i a ha
  have := betweenD (x:=p i) (y:=q i) lo hi
  unfold affineD
  grind

theorem OnGrid.leg (g : OnGrid W S) (h : IncidentD W p q) (hp : S p) (hq : S q)
    (t : K) (lo : 0 ≤ t) (hi : t ≤ 1) : S (affineD p q t) := by
  by_cases zt : t = 0
  · rwa [show affineD p q t = p by subst t; funext i; unfold affineD; grind]
  exact g _ _ (h.line (by grind) hi) hq

end RN
