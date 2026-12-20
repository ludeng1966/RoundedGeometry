import CriticalLayers.GraphRetraction
import CriticalLayers.FanPaths

/-! Restrict the homotopy to an entire connected component, including
on the degenerate anchor slice at radius three. -/
open Lean.Grind Std RN Unified
namespace CriticalLayers
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
variable {d : Nat}
open Unified.Filtration
variable {S T U : VecD K d → Prop} {W : CutsD K d} {p q x y : VecD K d}
variable {a b r s t u v e : K} {c : VecD K d → K}


theorem Strong.component {R : K → VecD K d → VecD K d} (h : Strong a b S T R)
    (complete : CompleteD K) (m : T p)
    (one : ∀ y, T y → SameComponentD S p y → y = p) :
    Strong a b (SameComponentD S p) (fun x => x = p) R := by
  have incl (x) (e : SameComponentD S p x) : S x := by
    obtain ⟨_,_,w,u,_⟩ := e
    exact u _ w
  have stay (t) (l : a ≤ t) (k : t ≤ b) (x) (e : SameComponentD S p x) :
      SameComponentD S p (R t x) := by
    have part : JointOn a t S R := by
      intro u lo hi z hz ρ pos
      obtain ⟨δ,hδ,f⟩ := h.joint u lo (by grind) z hz ρ pos
      exact ⟨δ,hδ,fun v lower upper => f v lower (by grind)⟩
    have path := part.arc l (incl x e) (T:=S) (fun u i j => h.stay u i (by grind) x (incl x e))
    rw [h.start x (incl x e)] at path
    exact e.trans (path.same complete)
  have := h.interval
  refine ⟨h.interval,?_,h.joint.restrict incl,fun x e => h.start x (incl x e),
    fun x e => one _ (h.last x (incl x e)) (stay b (by grind) (by grind) x e),?_,stay⟩
  · rintro _ rfl
    exact (PolyD.point (h.sub _ m)).arc.same complete
  rintro t l k _ rfl
  exact h.fixed t l k _ m

open Wiring
namespace Station.Graph
variable {V J : Type} {n m : Nat} [DecidableEq V] [DecidableEq J]

theorem contractible_above (complete : CompleteD K) (L : Layout V J n m) (G : Net V J)
    (gt : rho K G.inside < r) (cap : r ≤ 3) (i : V) :
    let S := SafeMargin (makeProgram L G).Region r
    let p := embedPointD (K:=K) (probe L G i)
    Strong 0 1 (SameComponentD S p) (fun x => x=p)
      (fun t z => absolute L G (twoLegs (normal L G r) (project L G r) t (relative L G z))) := by
  have pos : 0 ≤ r := by unfold rho at gt; split at gt <;> grind
  dsimp only
  rw [embed_probe]
  apply (physical_graph L G pos cap).component complete
  · rw [PhysicalGraph,rel_abs,above_graph gt]
    exact ⟨i,rfl⟩
  intro y hy same
  have w := ((physical L G).margin r).symm.same.mp same
  rw [rel_abs] at w
  obtain ⟨j,eq⟩ := (above_graph gt _).mp hy
  rw [eq,station_iff complete pos] at w
  have e := (upper_iff gt).mp w.2
  rw [e,← eq,abs_rel]

end Station.Graph
end CriticalLayers
