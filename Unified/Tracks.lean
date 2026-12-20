import Unified.Runs

/-! Lateral moves within live slices, and axial moves whose two ends
are live. Interior ranks along an axial move may have either parity. -/
open Lean.Grind Std
namespace Unified
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
open RN Wiring Wiring.Frame Margin
namespace Rails
variable {f : Formula} {t : Nat} {e : K}
open Pillar
attribute [local instance] Semiring.natCast Ring.intCast
variable {p q : Site} {k l x z : Int} {j : Nat} {v : Port}

theorem Route.unit_run (a : Occupied (geom f) p) (b : Occupied (geom f) q)
    (m : Live p.k) (n : Live q.k) (one : AxisStep f p q) : Route K f t p q := by
  obtain ⟨i,h,same⟩ := one
  apply run a b m n i (by omega) _ same
  intro r lo hi
  by_cases z : coords f p i=r
  · exact ⟨p,a,z,fun _ _ => rfl⟩
  exact ⟨q,b,by omega,same⟩

theorem Route.facet (a : Occupied (geom f) p) (b : Occupied (geom f) q)
    (m : Live p.k) (n : Live q.k) (edge : Facet p q) : Route K f t p q := by
  rcases oriented f edge with eq|u|v
  · subst q; exact .refl a m
  · exact .unit_run a b m n u
  exact .rev (.unit_run b a n m v)

theorem Route.across {y : Int} (u : Live k)
    (all : ∀ w, z ≤ w → w ≤ y → Occupied (geom f) ⟨k,x,w⟩) (zy : z < y) :
    Route K f t ⟨k,x,z⟩ ⟨k,x,y⟩ := by
  have a := all z (by omega) (by omega)
  have b := all y (by omega) (by omega)
  have fixed (s r : Int) (i : Fin 3) (m : i ≠ 2) :
      coords f ⟨k,x,s⟩ i = coords f ⟨k,x,r⟩ i := by
    rcases (show i=0 ∨ i=1 by omega) with rfl|rfl <;> simp [coords,triple]
  apply run a b u u 2 _ _ (fixed y z)
  · simp [coords,triple,rank,zInput]; omega
  intro r lo hi
  let w := r + block f (baseExp f) + block f 2 + 9*ticks f/8
  simp only [coords,triple,rank,zInput,show (2:Fin 3)≠0 by decide,show (2:Fin 3)≠1 by decide,
    ↓reduceIte] at lo hi
  refine ⟨_,all w (by unfold w; omega) (by unfold w; omega),?_,fixed w z⟩
  simp [coords,triple,rank,zInput,w]; omega

theorem Route.along (u : Live k) (v : Live l)
    (all : ∀ w, k ≤ w → w ≤ l → Occupied (geom f) ⟨w,x,z⟩) (kl : k < l) :
    Route K f t ⟨k,x,z⟩ ⟨l,x,z⟩ := by
  have a := all k (by omega) (by omega)
  have b := all l (by omega) (by omega)
  have fixed (s r : Int) (i : Fin 3) (m : i ≠ 0) :
      coords f ⟨s,x,z⟩ i = coords f ⟨r,x,z⟩ i := by
    simp only [coords,triple,ite_eq_right m]
  apply run a b u v 0 _ _ (fixed l k)
  · simp [coords,triple,anchorRank]; omega
  intro r lo hi
  let w := r - anchorRank f 0
  simp [coords,triple,anchorRank] at lo hi
  refine ⟨_,all w (by unfold w anchorRank; omega) (by unfold w anchorRank; omega),?_,fixed w k⟩
  simp [coords,triple,w,anchorRank]; omega

theorem Route.vertical {y : Int} (a : Station (geom f) j v ⟨k,x,z⟩)
    (b : Station (geom f) j v ⟨k,x,y⟩) (u : Live k) :
    Route K f t ⟨k,x,z⟩ ⟨k,x,y⟩ := by
  have interval {a b w : Int} (l : Station (geom f) j v ⟨k,x,a⟩)
      (h : Station (geom f) j v ⟨k,x,b⟩) (i : a≤w) (m : w≤b) :
      Occupied (geom f) ⟨k,x,w⟩ :=
    .inl ⟨j,v,l.1,l.2.1,l.2.2.1,l.2.2.2.1,band_between l.2.2.2.2 h.2.2.2.2 i m⟩
  rcases (show z<y ∨ z=y ∨ y<z by omega) with lt|rfl|gt
  · exact .across u (fun _ => interval a b) lt
  · exact .refl a.inSet u
  exact .rev (.across u (fun _ => interval b a) gt)

end Rails
end Unified
