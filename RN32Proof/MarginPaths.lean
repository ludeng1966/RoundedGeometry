import GeometryCore.Cubes
open Lean.Grind Std
namespace RN
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
variable {d : Nat}
def ErodedPathD (S : VecD K d → Prop) (p q : VecD K d) (e : K) :=
  PolyD (SafeMargin S e) p q
def StrictErodedPathD (S : VecD K d → Prop) (p q : VecD K d) (e : K) :=
  ∃ r, e < r ∧ PolyD (fun z => ∀ y, BallD z r y → S y) p q
variable {S : VecD K d → Prop} {p v : VecD K d} {e r : K}
theorem downMargin (h : ErodedPathD S p v r) (le : e ≤ r) : ErodedPathD S p v e :=
  path_monoD (fun _ a y b => a y fun i => by have := b i; grind) h
theorem strictMargin : StrictErodedPathD S p v e ↔ ∃ r, e < r ∧ ErodedPathD S p v r := by
  constructor
  · rintro ⟨t,l,h⟩
    exact ⟨(e+t)/2,by grind,path_monoD (fun _ a y b => a y fun i => by have := b i; grind) h⟩
  · rintro ⟨t,l,h⟩
    exact ⟨t,l,path_monoD (fun _ a y b => a y fun i => by have := b i; grind) h⟩
theorem endsMargin (h : PolyD S p v) : S p ∧ S v := by
  induction h with
  | rev _ ih => exact ih.symm
  | join _ _ a b => exact ⟨a.1,b.2⟩
  | @leg a b g =>
    have u := g 0 (by grind) (by grind)
    have w := g 1 (by grind) (by grind)
    rw [show affineD a b 0 = a by funext i; unfold affineD; grind] at u
    rw [show affineD a b 1 = b by funext i; unfold affineD; grind] at w
    exact ⟨u,w⟩
end RN
