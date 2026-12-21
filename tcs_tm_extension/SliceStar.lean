import SliceDomain
import RN32Proof.QueryStar

/-! The incident star of a point is the product of the closed rank
hulls through that point. All members must pass, and their witnessing
guards may differ. -/
open Lean.Grind Std RN Unified
namespace Wiring.Phase.Guards.Front
open Unified.Rails.Endpoint Wiring.RealAxis
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
variable {I : Instance} {F : Rank.Format} {σ : Bool}
variable {x : VecD K 3} {v : VecD Int 3}

def incidentRank (I : Instance) (x : VecD K 3) (v : VecD Int 3) :=
  ∀ t, wall (unitOf K (fmt I)) (fmt I) (v t-1) ≤ x t ∧
    x t ≤ wall (unitOf K (fmt I)) (fmt I) (v t)

theorem rank_at_point (ok : I.Legal) (m : frame I σ x) :
    ∃ v : VecD Int 3, ∀ t, (box I t).a ≤ v t ∧ v t ≤ (box I t).b ∧
      Cell (unitOf K (fmt I)) (fmt I) (v t) (x t) := by
  have ex (t : Fin 3) : ∃ i, (box I t).a ≤ i ∧ i ≤ (box I t).b ∧
      Cell (unitOf K (fmt I)) (fmt I) i (x t) := by
    have b := clipped (K:=K) ok t
    have g := (box I t).valid
    have h := window_weak (m t)
    by_cases l : x t = ratLineD (I.body.lo t)
    · exact ⟨_,Int.le_refl _,g,l.symm ▸ b.left⟩
    by_cases r : x t = ratLineD (I.body.hi t)
    · exact ⟨_,g,Int.le_refl _,r.symm ▸ b.right⟩
    have := b.left.1; have := b.right.2
    exact Clip.interior_rank b.positive g (by grind) (by grind)
  exact ⟨fun t => Classical.choose (ex t),fun t => Classical.choose_spec (ex t)⟩

theorem star_close (ok : I.Legal) (a : frame I true x) :
    ∃ e : K, 0 < e ∧ ∀ y, BallD x e y → frame I true y ∧
      ∃ v, incidentRank I x v ∧ ∀ t, Cell (unitOf K (fmt I)) (fmt I) (v t) (y t) := by
  obtain ⟨u,hu,c⟩ := frame_open a
  have ex (t : Fin 3) := exclude_farD (mesh K (fmt I)) (x t) (box I t).a (box I t).b
  have prop (t) := Classical.choose_spec (ex t)
  obtain ⟨d,hd,m⟩ := finite_radius (fun t => Classical.choose (ex t)) (fun t => (prop t).1)
  have small : ∃ r : K, 0 < r ∧ r ≤ u ∧ r ≤ d := by
    by_cases h : u ≤ d
    · exact ⟨u,by grind⟩
    exact ⟨d,by grind⟩
  obtain ⟨r,hr,ru,rd⟩ := small
  refine ⟨r,hr,?_⟩
  intro y b
  have z := c y (fun t => radius_reduceD (b t) ru)
  obtain ⟨v,g⟩ := rank_at_point ok z
  refine ⟨z,v,?_,fun t => (g t).2.2⟩
  intro t
  have q := radius_reduceD (radius_reduceD (b t) rd) (m t)
  have u := (prop t).2 (y t) q.1 q.2 _ (g t).1 (g t).2.1
    ((in_mesh _ _ _).mpr ⟨_,Int.le_refl _,Int.le_refl _,(g t).2.2⟩)
  rwa [mesh_left,mesh_right] at u

theorem star_iff (ok : I.Legal) :
    InteriorD I.body.Region x ↔ frame I true x ∧
      ∀ v, incidentRank I x v → acceptedRank I v := by
  constructor
  · intro h
    refine ⟨strict_frame h,?_⟩
    intro v u
    let B : RN.Box 3 := fun t => ⟨v t,v t⟩
    have hb : HullD (mesh3 K I) B x := by
      intro t
      simpa only [mesh3,B,mesh_left,mesh_right] using u t
    obtain ⟨r,hr,b⟩ := h
    obtain ⟨y,p,m,_⟩ := perturbD (fun _ _ _ h => mesh_strict _ h)
      (show liveND B from fun _ => Int.le_refl _) hb hr
    have c (t) : Cell (unitOf K (fmt I)) (fmt I) (v t) (y t) := by
      have a := p t
      simp only [B,mesh_left,mesh_right] at a
      exact ⟨.inl a.1,.inl a.2⟩
    exact (region_rank ok (strict_frame (ball_interiorD b y m)) c).mp (b y m)
  rintro ⟨a,u⟩
  obtain ⟨e,he,b⟩ := star_close ok a
  refine ⟨e,he,?_⟩
  intro y m
  obtain ⟨g,v,t,c⟩ := b y m
  exact (region_rank ok g c).mpr (u v t)

end Wiring.Phase.Guards.Front
