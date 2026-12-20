import RN32Proof.MarginPaths
open Lean.Grind Std
namespace RN
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
variable {d : Nat} {S : VecD K d → Prop} {e : K} {p q : VecD K d}
theorem strict_margin_iff_interior (complete : CompleteD K) (he : 0 ≤ e) :
    StrictErodedPathD S p q e ↔ ErodedPathD (InteriorD S) p q e := by
  constructor
  · rintro ⟨r,hr,h⟩
    apply path_monoD _ h
    intro z g y hy
    exact ⟨r-e,by grind,fun w hw => g w fun i => by have := hy i;have := hw i;grind⟩
  intro h
  apply strictMargin.mpr
  induction h with
  | rev _ ih =>
    obtain ⟨r,hr,g⟩ := ih
    exact ⟨r,hr,PolyD.rev g⟩
  | join _ _ a b =>
    obtain ⟨r,hr,g⟩ := a
    obtain ⟨s,hs,k⟩ := b
    by_cases l : r ≤ s
    · exact ⟨r,hr,PolyD.join g (downMargin k l)⟩
    · exact ⟨s,hs,PolyD.join (downMargin g (by grind)) k⟩
  | @leg x y seg =>
    obtain ⟨r,hr,g⟩ := compactMargin complete (fun t v => SafeMargin S (e+v) (affineD x y t))
      (fun _ _ _ l h w hw => h w fun i => by have := hw i;grind)
      0 1 (by grind) (by
        intro t lo hi
        obtain ⟨s,hs,k⟩ := expandMargin complete he (seg t lo hi)
        obtain ⟨δ,hδ,c⟩ := line_continuousD x y t (s/2) (by grind)
        refine ⟨δ,s/2,hδ,by grind,?_⟩
        intro u _ _ left right w hw
        apply k w
        intro i
        have := c u left right i
        have := hw i
        grind)
    exact ⟨e+r,by grind,PolyD.leg g⟩
end RN
