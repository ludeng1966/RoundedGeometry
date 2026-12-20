import Erosion
open Lean.Grind Std RN Wiring
namespace Margin
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
variable {d : Nat} {S T : VecD K d → Prop} {x y z : VecD K d} {e r t : K} {σ : Bool}
variable {X : Type} {A : X → Prop} {E : X → X → Prop} {p q : X}

/-- One common partition per coordinate, restricted to any chosen family
of product labels. Boundary ownership may be open, closed or half-open. -/
structure Products (X K : Type) (d : Nat) where
  lo : X → VecD K d
  hi : X → VecD K d
  slot : X → Fin d → K → Prop

namespace Products
variable {C : Products X K d}

def Room (C : Products X K d) (p : X) (x : VecD K d) (e : K) :=
  ∀ i, C.lo p i + e < x i ∧ x i + e < C.hi p i
def Hull (C : Products X K d) (p : X) (x : VecD K d) :=
  ∀ i, C.lo p i ≤ x i ∧ x i ≤ C.hi p i
def Member (C : Products X K d) (p : X) (x : VecD K d) := ∀ i, C.slot p i (x i)
def Region (C : Products X K d) (A : X → Prop) (x : VecD K d) :=
  ∃ p, A p ∧ C.Member p x

def Mid (C : Products X K d) (p : X) : VecD K d :=
  fun i => (C.lo p i+C.hi p i)/2

structure Regular (C : Products X K d) (A : X → Prop) : Prop where
  hull : ∀ {p}, A p → ∀ i y, C.slot p i y → C.lo p i ≤ y ∧ y ≤ C.hi p i
  openSlot : ∀ {p}, A p → ∀ i y, C.lo p i < y → y < C.hi p i → C.slot p i y
  common : ∀ {p q}, A p → A q → ∀ i y, C.slot p i y → C.slot q i y →
     ∀ z, C.slot p i z → C.slot q i z

def Thick (C : Products X K d) (A : X → Prop) (e : K) :=
  ∀ p, A p → ∀ i, C.lo p i+2*e < C.hi p i

/-- A common facet, oriented from the lower to the upper slot. The
shared wall belongs to at least one of the two safe products. -/
def Glue (C : Products X K d) (p q : X) :=
  ∃ i, C.hi p i = C.lo q i ∧
    (C.slot p i (C.hi p i) ∨ C.slot q i (C.hi p i)) ∧
    ∀ j, j ≠ i → C.lo p j = C.lo q j ∧ C.hi p j = C.hi q j

def Facets (C : Products X K d) (A : X → Prop) (E : X → X → Prop) :=
  ∀ p q, A p → A q → E p q → p = q ∨ C.Glue p q ∨ C.Glue q p

omit [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K] in
theorem Regular.bound (g : C.Regular A) (a : A p) (m : C.Member p x) : C.Hull p x :=
  fun i => g.hull a i _ (m i)

theorem Thick.down (h : C.Thick A e) (l : r ≤ e) : C.Thick A r :=
  fun p u i => by have := h p u i; grind

theorem Thick.room (h : C.Thick A e) (a : A p) : C.Room p (C.Mid p) e := by
  intro i; have := h p a i; unfold Mid; grind

theorem Room.member (h : C.Room p x e) (g : C.Regular A) (a : A p) (he : 0 ≤ e) :
    C.Member p x := by
  intro i
  have := h i
  exact g.openSlot a i _ (by grind) (by grind)

theorem Room.erode (h : C.Room p x e) (g : C.Regular A) (a : A p) (σ : Bool) :
    Erode (C.Region A) σ e x := by
  intro y b
  have c (i : Fin d) : C.lo p i < y i ∧ y i < C.hi p i := by
    have := b i; have := h i; grind
  have ok (z) (v : ∀ i, C.lo p i < z i ∧ z i < C.hi p i) : C.Region A z :=
    ⟨p,a,fun i => g.openSlot a i _ (v i).1 (v i).2⟩
  split
  · exact open_box c ok
  exact ok y c

/-- Given a center that survives a closed cube test, any point between
it and an interior target with room for that same radius survives. An
outlying coordinate is replaced by the original center coordinate. -/
theorem inward (g : C.Regular A) (he : 0 ≤ e) (a : A p) (v : C.Member p x)
    (h : SafeMargin (C.Region A) e x) (m : C.Room p y e) (b : BoxBetween x y z) :
    SafeMargin (C.Region A) e z := by
  classical
  intro w cw
  let u := fun i => if x i-e ≤ w i ∧ w i ≤ x i+e then w i else x i
  have old : ClosedBallD x e u := by
    intro i; unfold u; split <;> grind
  obtain ⟨q,t,s⟩ := h u old
  refine ⟨q,t,?_⟩
  intro i
  have r := s i
  unfold u at r
  split at r
  · exact r
  apply g.common a t i _ (v i) r
  have := b i; have := m i; have := cw i; have := g.bound a v i
  exact g.openSlot a i _ (by grind) (by grind)

/-- A survivor on either track joins its own product midpoint. Compactness
is used only to obtain slack for an interior-track closed cube. -/
theorem to_mid (complete : CompleteD K) (g : C.Regular A) (he : 0 ≤ e) (h : C.Thick A e)
    (a : A p) (v : C.Member p x) (s : Erode (C.Region A) σ e x) :
    PolyD (Erode (C.Region A) σ e) x (C.Mid p) := by
  have m := h.room a
  cases σ
  · exact .leg fun t l u => inward g he a v s m (between_line _ _ l u)
  obtain ⟨r,hr,room⟩ := expandMargin complete he s
  obtain ⟨b,hb,k⟩ := finite_radius (fun i => (C.Mid p i-C.lo p i-e)/2)
    (by intro i; have := m i; unfold Mid at *; grind)
  obtain ⟨δ,hδ,l,j⟩ : ∃ δ, 0 < δ ∧ δ ≤ b ∧ δ ≤ r := by
    by_cases o : b ≤ r
    · exact ⟨b,hb,by grind,o⟩
    exact ⟨r,hr,by grind,by grind⟩
  have far : C.Room p (C.Mid p) (e+δ) := by
    intro i
    have := k i
    have := m i
    unfold Mid at *; grind
  have old : SafeMargin (C.Region A) (e+δ) x :=
    fun w hw => room w (fun i => by have := hw i; grind)
  exact .leg fun t low high => strict_room
    (inward g (by grind) a v old far (between_line _ _ low high)) (by grind) true

end Products
end Margin
