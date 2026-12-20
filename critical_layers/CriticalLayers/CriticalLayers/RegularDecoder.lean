import CriticalLayers.EndpointLoss
import CriticalLayers.GapTheorem

/-! The exact residual data at a regular radius. Only the two endpoint
membership tests are needed in addition to the field. The queried set S
need not itself be a grid set and the pins need not have positive slack. -/
open Lean.Grind Std RN Unified
namespace CriticalLayers
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
variable {d : Nat}
open Unified.Filtration
variable {S T U : VecD K d → Prop} {W : CutsD K d} {p q x y : VecD K d}
variable {a b r s t u v e : K} {c : VecD K d → K}


theorem Strong.arc_iff {R : K → VecD K d → VecD K d}
    (h : Strong a b S T R) (hp : S p) (hq : S q) :
    ArcD S p q ↔ ArcD T (R b p) (R b q) := by
  have := h.interval
  have link (x) (m : S x) : ArcD S x (R b x) := by
    have w := h.joint.arc (by grind) m (T:=S) (fun t l k => h.stay t l k x m)
    rwa [h.start x m] at w
  exact ⟨fun path => arc_image_on path h.self_inclusion.continuous h.last,
    fun path => ((link _ hp).join (path.mono h.sub)).join (link _ hq).rev⟩

theorem shared_model (g : Gap W a b) (grid : OnGrid W U) (f : FieldOf U c) :
    ∃ R : K → VecD K d → VecD K d, ∀ S : VecD K d → Prop, FieldOf S c →
      ∀ r, a < r → r < b → Strong a b (SafeMargin S r) (SafeOpenD U b) R :=
  ⟨push W c,fun _ m _ l k => common_strong_retract g grid f (Layer.closed g m l k)⟩

theorem membership_decoder (g : Gap W a b) (grid : OnGrid W U) (f : FieldOf U c)
    (l : a < r) (k : r < b) (s : FieldOf S c) :
    ArcD (SafeMargin S r) p q ↔ SafeMargin S r p ∧ SafeMargin S r q ∧
      ArcD (fun x => r ≤ c x) p q := by
  have n : 0 ≤ r := by have := g.nonneg; grind
  have sub (x) (h : SafeMargin S r x) := s.closed_bound n h
  constructor
  · intro path
    refine ⟨?_,?_,path.mono sub⟩
    · obtain ⟨γ,v,_,h,_⟩ := path
      rw [← v]; exact h _ (by grind) (by grind)
    obtain ⟨γ,_,v,h,_⟩ := path
    rw [← v]; exact h _ (by grind) (by grind)
  rintro ⟨hp,hq,path⟩
  have weak : Layer a b c (fun x => r ≤ c x) :=
    ⟨fun _ m => by grind,fun _ m => by grind,fun _ _ m lt => by grind⟩
  have d := common_strong_retract g grid f (Layer.closed g s l k)
  have w := common_strong_retract g grid f weak
  exact (d.arc_iff hp hq).mpr ((w.arc_iff (sub p hp) (sub q hq)).mp path)

theorem regular_decoder (pos : 0 < r) (no : ¬ Collision W r)
    (grid : OnGrid W U) (f : FieldOf U c) (s : FieldOf S c) :
    ArcD (SafeMargin S r) p q ↔ SafeMargin S r p ∧ SafeMargin S r q ∧
      ArcD (fun x => r ≤ c x) p q := by
  obtain ⟨_,_,gap,l,k⟩ := (gap_or_collision W pos).resolve_left no
  exact membership_decoder gap grid f l k s

theorem collision_of_shared_pins (pos : 0 < r) (grid : OnGrid W U)
    (f : FieldOf U c) (s : FieldOf S c) (t : FieldOf T c)
    (yes : ArcD (SafeMargin S r) p q) (no : ¬ArcD (SafeMargin T r) p q)
    (hp : SafeMargin T r p) (hq : SafeMargin T r q) : Collision W r := by
  apply Classical.byContradiction
  intro free
  have path := ((regular_decoder pos free grid f s).mp yes).2.2
  exact no ((regular_decoder pos free grid f t).mpr ⟨hp,hq,path⟩)

theorem pin_table_decoder {I : Type} (P : I → VecD K d) (pos : 0 < r)
    (no : ¬ Collision W r) (grid : OnGrid W U)
    (f : FieldOf U c) (s : FieldOf S c) (t : FieldOf T c) :
    (∀ i j, ArcD (SafeMargin S r) (P i) (P j) ↔ ArcD (SafeMargin T r) (P i) (P j)) ↔
      ∀ i, SafeMargin S r (P i) ↔ SafeMargin T r (P i) := by
  constructor
  · have self (V : VecD K d → Prop) (x) : ArcD V x x ↔ V x := by
      refine ⟨?_,fun h => (PolyD.point h).arc⟩
      rintro ⟨γ,m,_,h,_⟩
      rw [← m]; exact h _ (by grind) (by grind)
    intro eq i
    simpa only [self] using eq i i
  intro eq i j
  rw [regular_decoder pos no grid f s,regular_decoder pos no grid f t,eq,eq]

end CriticalLayers
