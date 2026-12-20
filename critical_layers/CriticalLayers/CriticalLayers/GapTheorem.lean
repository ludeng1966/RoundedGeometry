import CriticalLayers.OneSided
import CriticalLayers.GapRetraction

/-! Public quantitative theorem and the inclusion diagrams. -/
open Lean.Grind Std RN Unified
namespace CriticalLayers
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
variable {d : Nat}
open Unified.Filtration
variable {S T U : VecD K d → Prop} {W : CutsD K d} {p q x y : VecD K d}
variable {a b r s t u v e : K} {c : VecD K d → K}

variable {R : K → VecD K d → VecD K d}

structure FlowSpec (S : VecD K d → Prop) (a b : K) (c : VecD K d → K)
    (R : K → VecD K d → VecD K d) : Prop where
  field : FieldOf S c
  joint : JointOn a b (SafeMargin (InteriorD S) a) R
  common : ∀ T, Layer a b c T → Strong a b T (SafeOpenD S b) R
  height : ∀ x, a < c x → ∀ v, a ≤ v → v ≤ b → c (R v x) = raised (c x) v
  fixed : ∀ x v, v ≤ c x → R v x = x
  speed : ∀ x, a < c x → ∀ u v, a ≤ u → u ≤ v → v ≤ b → ∀ e, 0 ≤ e →
    (ClosedBallD (R u x) e (R v x) ↔ raised (c x) v - raised (c x) u ≤ e)
  comp : ∀ x, a < c x → ∀ u v, a ≤ u → u ≤ v → v ≤ b →
    R v (R u x) = R v x ∧ R u (R v x) = R v x
  line : ∀ x, a < c x → c x < b → ∀ t, 0 ≤ t → t ≤ 1 →
    R (c x+t*(b-c x)) x = affineD x (R b x) t
  nearest : ∀ x, a < c x → ∀ v, a < v → v ≤ b →
    Nearest (SafeOpenD S v) x (R v x) (raised (c x) v - c x)
  image : ∀ v, a < v → v ≤ b → ∀ y,
    SafeOpenD S v y ↔ ∃ x, SafeMargin (InteriorD S) a x ∧ R v x = y
  closed : ∀ u, a < u → u ≤ b → ∀ x,
    SafeOpenD S u x ↔ ∃ y, SafeOpenD S b y ∧ ClosedBallD x (b-u) y
  strict : ∀ u, a ≤ u → u < b → ∀ x,
    SafeMargin (InteriorD S) u x ↔ ∃ y, SafeOpenD S b y ∧ BallD x (b-u) y
  closure : ∀ u, a < u → u < b →
    (metricD K d).closure (SafeMargin (InteriorD S) u) = SafeOpenD S u ∧
    (metricD K d).closure (SafeMargin S u) = SafeOpenD S u

theorem quantitative_gap (complete : CompleteD K) (dim : 0 < d) (box : BoxBoundD S)
    (grid : OnGrid W S) (g : Gap W a b) : ∃ c R, FlowSpec S a b c R := by
  obtain ⟨c,f⟩ := field_exists complete dim box
  have D := Layer.strict g f complete (by grind : a ≤ a) g.lt
  exact ⟨c,push W c,f,(common_strong_retract g grid f D).joint,
    fun _ => common_strong_retract g grid f,fun _ m _ _ hi => push_height g grid f m hi,
    fun _ _ => push_fixed W,fun _ m _ _ _ l k _ => push_distance g grid f m l k,
    fun _ m _ _ _ l k => push_comp g grid f m l k,fun _ _ _ _ l _ => push_line W (by grind) l,
    fun _ m _ => nearest_core g grid f m,fun _ l k _ => push_range g grid f complete l k,
    fun _ l k _ => recover_closed g grid f l k,fun _ l k _ => recover_open g grid f complete l k,
    fun _ => closure_levels g grid f complete⟩

theorem FlowSpec.chain (h : FlowSpec S a b c R) (complete : CompleteD K)
    (g : Gap W a b) (l : a < u) (k : u < b) :
    InclusionEquiv a b (SafeMargin (InteriorD S) a) (SafeOpenD S u) R ∧
    InclusionEquiv a b (SafeOpenD S u) (SafeMargin S u) R ∧
    InclusionEquiv a b (SafeMargin S u) (SafeMargin (InteriorD S) u) R ∧
    InclusionEquiv a b (SafeMargin (InteriorD S) u) (SafeOpenD S b) R := by
  have A := h.common _ (Layer.strict g h.field complete (by grind) g.lt)
  have B := h.common _ (Layer.limit g h.field l (by grind : u ≤ b))
  have C := h.common _ (Layer.closed g h.field l k)
  have D := h.common _ (Layer.strict g h.field complete (by grind) k)
  exact ⟨A.equivalence B (from_higher l),B.equivalence C closed_into_limit,
    C.equivalence D strict_into_closed,D.self_inclusion⟩

theorem component_chain (complete : CompleteD K) (dim : 0 < d) (box : BoxBoundD S)
    (grid : OnGrid W S) (g : Gap W a b) (l : a < u) (k : u < b) :
    Preserves (SafeMargin (InteriorD S) a) (SafeOpenD S u) ∧
    Preserves (SafeOpenD S u) (SafeMargin S u) ∧
    Preserves (SafeMargin S u) (SafeMargin (InteriorD S) u) ∧
    Preserves (SafeMargin (InteriorD S) u) (SafeOpenD S b) := by
  obtain ⟨_,_,h⟩ := quantitative_gap complete dim box grid g
  obtain ⟨j,m,n,o⟩ := h.chain complete g l k
  exact ⟨j.preserves complete,m.preserves complete,n.preserves complete,o.preserves complete⟩

theorem critical_equivalences (complete : CompleteD K) (dim : 0 < d) (box : BoxBoundD S)
    (grid : OnGrid W S) (g : Gap W a r) (h : Gap W r b)
    (l : a < s) (m : s < r) (n : r < t) (k : t < b) :
    ∃ F G, InclusionEquiv a r (SafeMargin S s) (SafeOpenD S r) F ∧
      InclusionEquiv r b (SafeMargin (InteriorD S) r) (SafeMargin S t) G := by
  obtain ⟨_,F,z⟩ := quantitative_gap complete dim box grid g
  obtain ⟨_,G,v⟩ := quantitative_gap complete dim box grid h
  have sm := v.common _ (Layer.closed h v.field n k)
  have lg := v.common _ (Layer.strict h v.field complete (by grind) h.lt)
  exact ⟨F,G,(z.common _ (Layer.closed g z.field l m)).self_inclusion,
    lg.equivalence sm (fun x y => from_higher n x (closed_into_limit _ y))⟩

end CriticalLayers
