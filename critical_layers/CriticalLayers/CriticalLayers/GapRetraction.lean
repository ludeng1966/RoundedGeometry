import CriticalLayers.Recovery

/-! Common strong deformation retraction and explicit homotopy inverses
to the inclusions. All continuity assertions are relative to their domain. -/
open Lean.Grind Std RN Unified
namespace CriticalLayers
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
variable {d : Nat}
open Unified.Filtration
variable {S T U : VecD K d → Prop} {W : CutsD K d} {p q x y : VecD K d}
variable {a b r s t u v e : K} {c : VecD K d → K}

variable {R : K → VecD K d → VecD K d} {C D : VecD K d → Prop}

structure Strong (a b : K) (D C : VecD K d → Prop) (R : K → VecD K d → VecD K d) : Prop where
  interval : a < b
  sub : ∀ x, C x → D x
  joint : JointOn a b D R
  start : ∀ x, D x → R a x = x
  last : ∀ x, D x → C (R b x)
  fixed : ∀ t, a ≤ t → t ≤ b → ∀ x, C x → R t x = x
  stay : ∀ t, a ≤ t → t ≤ b → ∀ x, D x → D (R t x)

/-- Both composites are homotopic to the corresponding identity,
using the very same homotopy. The inverse is R b restricted to S. -/
structure InclusionEquiv (a b : K) (S T : VecD K d → Prop)
    (R : K → VecD K d → VecD K d) : Prop where
  interval : a < b
  sub : ∀ x, T x → S x
  inverse : ∀ x, S x → T (R b x)
  continuous : ContinuousOnD S (R b)
  joint : JointOn a b S R
  start : ∀ x, S x → R a x = x
  inLarge : ∀ t, a ≤ t → t ≤ b → ∀ x, S x → S (R t x)
  inSmall : ∀ t, a ≤ t → t ≤ b → ∀ x, T x → T (R t x)

theorem Strong.equivalence (big : Strong a b S C R) (little : Strong a b T C R)
    (incl : ∀ x, T x → S x) : InclusionEquiv a b S T R := by
  have := big.interval
  exact ⟨big.interval,incl,fun x m => little.sub _ (big.last x m),
    big.joint.slice (by grind) (by grind),big.joint,big.start,big.stay,little.stay⟩

theorem Strong.self_inclusion (h : Strong a b S C R) : InclusionEquiv a b S C R := by
  have := h.interval
  refine ⟨h.interval,h.sub,h.last,h.joint.slice (by grind) (by grind),h.joint,h.start,h.stay,?_⟩
  intro t l k x m
  rwa [h.fixed t l k x m]

/-- Continuous images of connected witnesses, without a grid hypothesis. -/
theorem component_image_on {F : VecD K d → VecD K d} (h : SameComponentD S p q)
    (f : ContinuousOnD S F) (sub : ∀ x, S x → T (F x)) :
    SameComponentD T (F p) (F q) := by
  obtain ⟨B,m,n,inc,con⟩ := h
  let A := fun z => ∃ y, B y ∧ F y = z
  refine ⟨A,⟨p,m,rfl⟩,⟨q,n,rfl⟩,?_,?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact sub _ (inc _ hx)
  rintro _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩ k loc
  apply con x y hx hy (fun z => k (F z))
  intro z hz
  obtain ⟨U,⟨r,hr,v⟩,u⟩ := loc _ ⟨z,hz,rfl⟩
  obtain ⟨e,he,w⟩ := f z (inc _ hz) r hr
  exact ⟨BallD z e,⟨e,he,fun _ near => near⟩,fun t near ht =>
    u _ (v _ (w t (inc _ ht) near)) ⟨t,ht,rfl⟩⟩

theorem InclusionEquiv.preserves (h : InclusionEquiv a b S T R) (complete : CompleteD K) :
    Preserves S T := by
  have := h.interval
  have trajectory (x) (m : T x) : SameComponentD T x (R b x) := by
    have z := h.joint.arc (by grind) (h.sub _ m) (T:=T) (fun t l k => h.inSmall t l k x m)
    rw [h.start x (h.sub _ m)] at z
    exact z.same complete
  refine ⟨h.sub,?_,?_⟩
  · intro x y m n path
    exact ((trajectory x m).trans (component_image_on path h.continuous h.inverse)).trans
      (trajectory y n).flipped
  intro x m
  have z := h.joint.arc (by grind) m (T:=S) (fun t l k => h.inLarge t l k x m)
  rw [h.start x m] at z
  exact ⟨_,h.inverse x m,z.same complete⟩

/-- This also permits arbitrary decisions on the equality layer
between the strict and weak level sets. -/
structure Layer (a b : K) (c : VecD K d → K) (T : VecD K d → Prop) : Prop where
  below : ∀ x, T x → a < c x
  core : ∀ x, b ≤ c x → T x
  higher : ∀ x y, T x → c x < c y → T y

theorem Layer.strict (g : Gap W a b) (f : FieldOf S c) (complete : CompleteD K)
    (l : a ≤ u) (h : u < b) : Layer a b c (SafeMargin (InteriorD S) u) := by
  have := g.nonneg
  have eq (x) := f.strict_iff (x:=x) complete (by grind : 0 ≤ u)
  exact ⟨fun x m => by have := (eq x).mp m; grind,fun x _ => (eq x).mpr (by grind),
    fun x y m _ => (eq y).mpr (by have := (eq x).mp m; grind)⟩

theorem Layer.closed (g : Gap W a b) (f : FieldOf S c)
    (l : a < u) (h : u < b) : Layer a b c (SafeMargin S u) := by
  have := g.nonneg
  have nu : 0 ≤ u := by grind
  exact ⟨fun _ m => by have := f.closed_bound nu m; grind,
    fun _ _ => f.closed_of_lt nu (by grind),
    fun _ _ m _ => f.closed_of_lt nu (by have := f.closed_bound nu m; grind)⟩

theorem Layer.limit (g : Gap W a b) (f : FieldOf S c)
    (l : a < u) (h : u ≤ b) : Layer a b c (SafeOpenD S u) := by
  have := g.nonneg
  have eq (x) := f.limit_iff (x:=x) (by grind : 0 < u)
  exact ⟨fun x m => by have := (eq x).mp m; grind,fun x _ => (eq x).mpr (by grind),
    fun x y m _ => (eq y).mpr (by have := (eq x).mp m; grind)⟩

theorem common_strong_retract (g : Gap W a b) (grid : OnGrid W S) (f : FieldOf S c)
    (layer : Layer a b c T) : Strong a b T (SafeOpenD S b) (push W c) := by
  have := g.nonneg
  have := g.lt
  have pos : 0 < b := by grind
  refine ⟨g.lt,fun x m => layer.core _ ((f.limit_iff pos).mp m),
    (push_joint g f).restrict layer.below,fun x m => push_fixed W (by have := layer.below x m; grind),
    fun x m => (nearest_core g grid f (layer.below x m) g.lt (by grind)).1,?_,?_⟩
  · intro t _ _ x m
    have := (f.limit_iff pos).mp m
    exact push_fixed W (by grind)
  intro t _ h x m
  by_cases k : t ≤ c x
  · rwa [push_fixed W k]
  apply layer.higher x _ m
  rw [push_height g grid f (layer.below x m) h]
  have := raised_spec (c x) t
  grind

theorem empty_core (g : Gap W a b) (grid : OnGrid W S) (f : FieldOf S c)
    (empty : ∀ x, ¬SafeOpenD S b x) (layer : Layer a b c T) : ∀ x, ¬T x :=
  fun x m => empty _ ((common_strong_retract g grid f layer).last x m)

end CriticalLayers
