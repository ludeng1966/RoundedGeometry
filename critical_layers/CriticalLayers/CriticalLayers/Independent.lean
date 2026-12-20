import CriticalLayers.OneSided

/-! Component-level check of all four arrows. The proof uses only
one-sided inclusions and requires no dimension witness. -/
open Lean.Grind Std RN Unified
namespace CriticalLayers
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
variable {d : Nat}
open Unified.Filtration
variable {S T U : VecD K d → Prop} {W : CutsD K d} {p q x y : VecD K d}
variable {a b r s t u v e : K} {c : VecD K d → K}


theorem shrink_gap (g : Gap W a b) (l : a ≤ s) (m : s < t) (k : t ≤ b) : Gap W s t := by
  refine ⟨by have := g.nonneg; grind,m,?_⟩
  intro i x mx y my lt
  have := g.exclude i x mx y my lt
  grind

theorem enlarge_component (sub : ∀ x, T x → S x) (p : SameComponentD T x y) :
    SameComponentD S x y := by
  obtain ⟨A,l,r,h,k⟩ := p
  exact ⟨A,l,r,fun z m => sub z (h z m),k⟩

theorem flip_component (p : SameComponentD S x y) : SameComponentD S y x := by
  obtain ⟨A,l,r,h,k⟩ := p
  exact ⟨A,r,l,h,k⟩

theorem common_source (l : Preserves S T) (r : Preserves S U) (sub : ∀ x, U x → T x) :
    Preserves T U := by
  refine ⟨sub,fun a b p => r.reflects a b (enlarge_component l.sub p),?_⟩
  intro x m
  obtain ⟨y,w,p⟩ := r.meets x (l.sub _ m)
  exact ⟨y,w,l.reflects m (sub _ w) p⟩

theorem common_target (l : Preserves S U) (r : Preserves T U) (sub : ∀ x, T x → S x) :
    Preserves S T := by
  refine ⟨sub,?_,?_⟩
  · intro x y u v p
    obtain ⟨a,ma,xa⟩ := r.meets x u
    obtain ⟨b,mb,yb⟩ := r.meets y v
    have ab := (flip_component (enlarge_component sub xa)).trans
      (p.trans (enlarge_component sub yb))
    exact (xa.trans (enlarge_component r.sub (l.reflects ma mb ab))).trans (flip_component yb)
  intro x m
  obtain ⟨y,w,p⟩ := l.meets x m
  exact ⟨y,r.sub _ w,p⟩

theorem independent_chain (g : Gap W a b) (grid : OnGrid W S) (complete : CompleteD K)
    (box : BoxBoundD S) (l : a < u) (k : u < b) :
    Preserves (SafeMargin (InteriorD S) a) (SafeOpenD S u) ∧
    Preserves (SafeOpenD S u) (SafeMargin S u) ∧
    Preserves (SafeMargin S u) (SafeMargin (InteriorD S) u) ∧
    Preserves (SafeMargin (InteriorD S) u) (SafeOpenD S b) := by
  have left := gap_preserves (shrink_gap g (by grind) l (by grind)) grid complete box
  have right := gap_preserves (shrink_gap g (by grind) k (by grind)) grid complete box
  exact ⟨left,common_source left (right_preserves g grid complete l k) closed_into_limit,
    common_target (left_preserves g grid complete box l k) right strict_into_closed,right⟩

end CriticalLayers
