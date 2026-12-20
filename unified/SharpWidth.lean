import ContactChains
open Lean.Grind Std RN Wiring
namespace Margin
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
variable {d : Nat} {S T : VecD K d → Prop} {x y z : VecD K d} {e r t : K} {σ : Bool}

/-- A single clipped rank product with all side lengths exactly 2e.
It can be placed strictly inside one cell by choosing the input scale. -/
def single (e : K) : Products Unit K 3 where
  lo := fun _ _ => -e
  hi := fun _ _ => e
  slot := fun _ _ t => -e ≤ t ∧ t ≤ e

def full {X : Type} : X → Prop := fun _ => True
def reflex {X : Type} : X → X → Prop := fun a b => a=b

theorem single_geometry (e : K) :
    (single e).Regular full ∧ (single e).Facets full reflex ∧ (single e).Chains full reflex ∧
    (∀ j i, (single e).hi j i - (single e).lo j i = 2*e) := by
  refine ⟨⟨fun _ _ _ h => h,?_,fun _ _ _ _ _ _ _ h => h⟩,?_,?_,?_⟩
  · intro p _ i y h k
    simp only [single] at *; grind
  · exact fun _ _ _ _ u => .inl u
  · intro p q a b _ _ _ _ _
    have eq : p=q := Subsingleton.elim _ _
    exact .step a b eq
  intro j i; simp only [single]; grind

omit [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] in
theorem single_region (e : K) (x : VecD K 3) :
    (single e).Region full x ↔ ∀ i, -e ≤ x i ∧ x i ≤ e :=
  ⟨fun ⟨_,_,v⟩ => v,fun v => ⟨(),trivial,v⟩⟩

theorem sharp_width (he : 0 < e) :
    Components (Erode ((single e).Region full) false e) 1 ∧
    Components (Erode ((single e).Region full) true e) 0 := by
  let z : VecD K 3 := fun _ => 0
  have survives : Erode ((single e).Region full) false e z := by
    intro w h
    apply (single_region e w).mpr
    intro i; have := h i; unfold z at *; grind
  have unique (x : VecD K 3) (a : Erode ((single e).Region full) false e x) : x=z := by
    have l := (single_region e _).mp (a (fun i => x i-e) (fun _ => by grind))
    have u := (single_region e _).mp (a (fun i => x i+e) (fun _ => by grind))
    funext i
    have := l i; have := u i; unfold z; grind
  have empty (x : VecD K 3) (a : Erode ((single e).Region full) true e x) : False := by
    have h : Erode ((single e).Region full) false e x :=
      fun y v => (metricD K 3).centre y _ (a y v)
    have eq := unique x h
    subst x
    have top : InteriorD ((single e).Region full) (fun _ => e) :=
      a _ (fun _ => by unfold z; grind)
    obtain ⟨r,hr,m⟩ := top
    have b := (single_region e _).mp (m (fun _ => e+r/2) (fun _ => by grind)) 0
    grind
  constructor
  · refine ⟨[z],⟨?_,?_,by simp⟩,rfl⟩
    · simpa using survives
    intro x a
    exact ⟨z,by simp,by rw [unique x a]; exact (componentClasses _).refl z survives⟩
  exact ⟨[],⟨by simp,fun x a => False.elim (empty x a),by simp⟩,rfl⟩

end Margin
