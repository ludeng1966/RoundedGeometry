import SliceTiles

/-! Exact semantics for both tracks. Positivity is applied to each
retained tile, while interior is taken only after union. -/
open Lean.Grind Std RN Unified
namespace Wiring.Phase.Guards.Front
open Unified.Rails.Endpoint Wiring.RealAxis
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
variable {I : Instance} {F : Rank.Format} {σ : Bool}
open Wiring.Frame
variable {x : VecD K 3} {v : VecD Int 3}

def acceptedRank (I : Instance) (v : VecD Int 3) :=
  ∃ u w, [u,w] ∈ I.body.words ∧ between I 1 u v ∧ between I 2 w v

def inBrick (b : RN.Box 3) (v : VecD Int 3) := ∀ t, (b t).a ≤ v t ∧ v t ≤ (b t).b

theorem brick_iff (a : Tag I) (v : VecD Int 3) :
    inBrick (brick I a) v ↔ v 0 = kRank I a.1 ∧
      between I 1 (gates I a.2).1 v ∧ between I 2 (gates I a.2).2 v := by
  let P := fun t => (brick I a t).a ≤ v t ∧ v t ≤ (brick I a t).b
  have e : inBrick (brick I a) v ↔ P 0 ∧ P 1 ∧ P 2 :=
    ⟨fun q => ⟨q 0,q 1,q 2⟩,fun q => each q.1 q.2.1 q.2.2⟩
  rw [e]
  have y : P 0 ↔ v 0 = kRank I a.1 :=
    ⟨fun m => Int.le_antisymm m.2 m.1,fun h => ⟨Int.le_of_eq h.symm,Int.le_of_eq h⟩⟩
  rw [y]
  apply and_congr_right
  intro h
  simp only [between,h]
  rfl

theorem ranks_in (ok : I.Legal) (t : Fin 3) {i : Int} (h : (box I t).a ≤ i ∧ i ≤ (box I t).b) :
    FiniteRank (fmt I) i := by
  have l := (endpoints (K:=Rat) ok t).1.1
  have r := (endpoints (K:=Rat) ok t).2.1
  unfold FiniteRank at *; omega

theorem region_rank (ok : I.Legal) (win : frame I σ x)
    (r : ∀ t, Cell (unitOf K (fmt I)) (fmt I) (v t) (x t)) :
    I.body.Region x ↔ acceptedRank I v := by
  rw [← region_eq ok]
  have bound (t : Fin 3) : (box I t).a ≤ v t ∧ v t ≤ (box I t).b := by
    have m := window_weak (win t)
    obtain ⟨a,b⟩ := endpoints (K:=K) ok t
    exact ⟨cell_order (Unified.unit_pos _) a.2 (r t) m.1,
      cell_order (Unified.unit_pos _) (r t) b.2 m.2⟩
  constructor
  · rintro ⟨_,u,m,h⟩
    have e : u = v := by
      funext t
      have a := m t
      rw [(legal_parts ok).1 t] at a
      exact RealAxis.unique (Unified.unit_pos _) a.2 (r t)
    exact e ▸ h
  intro h
  refine ⟨fun t => window_weak (win t),v,?_,h⟩
  intro t; rw [(legal_parts ok).1 t]
  exact ⟨ranks_in ok t (bound t),r t⟩

theorem rank_row (h : acceptedRank I v)
    (m : (box I 0).a ≤ v 0 ∧ v 0 ≤ (box I 0).b) :
    ∃ a : Tag I, a.1 ≤ H I ∧ inBrick (brick I a) v := by
  obtain ⟨u,w,row,l,r⟩ := h
  obtain ⟨i,e⟩ := gate_row row
  obtain ⟨j,b,q⟩ := rank_loc m
  refine ⟨(j,i),b,(brick_iff _ _).mpr ?_⟩
  simp only [e,q,l,r,and_self]

theorem raw_body (ok : I.Legal) (m : frame I σ x) :
    I.body.Region x ↔ Slices.body (mesh3 K I) (shape I σ) x := by
  constructor
  · intro h
    have ⟨b,u,r,t⟩ := (show cutRegion I x by rw [region_eq ok]; exact h)
    obtain ⟨a,ha,q⟩ := rank_row (v:=u) t (in_box ok 0 (b 0).1 (b 0).2 (r 0))
    have g : RealBox (mesh3 K I) (brick I a) x := by
      intro i
      have y := r i
      rw [(legal_parts ok).1 i] at y
      exact (in_mesh _ _ _).mpr ⟨u i,(q i).1,(q i).2,y.2⟩
    exact ⟨⟨a,ha,up_iff.mpr fun i => band_present (m i) (g i)⟩,g⟩
  rintro ⟨i,b⟩
  have q (t) := (in_mesh (fmt I) (shape I σ i t) (x t)).mp (b t)
  let u (t) := Classical.choose (q t)
  have a (t) := Classical.choose_spec (q t)
  have r : inBrick (brick I i.val) u := fun t => ⟨(a t).1,(a t).2.1⟩
  obtain ⟨_,v,w⟩ := (brick_iff _ _).mp r
  exact (region_rank ok m (v:=u) (fun t => (a t).2.2)).mpr
    ⟨_,_,gate_pair ok i.val.2,v,w⟩

theorem strict_frame (h : InteriorD I.body.Region x) : frame I true x := by
  obtain ⟨r,hr,m⟩ := h
  intro t
  have l := (m (fun i => x i-r/2) (fun i => by dsimp; grind)).1 t
  have u := (m (fun i => x i+r/2) (fun i => by dsimp; grind)).1 t
  simp only [window,↓reduceIte]
  dsimp only at l u
  grind

theorem frame_open (h : frame I true x) : InteriorD (frame I true) x := by
  simp only [frame,window,↓reduceIte] at h ⊢
  obtain ⟨r,hr,b⟩ := finite_radius (fun t => x t-ratLineD (I.body.lo t))
    (by intro t; have := h t; grind)
  obtain ⟨s,hs,c⟩ := finite_radius (fun t => ratLineD (I.body.hi t)-x t)
    (by intro t; have := h t; grind)
  have small : ∃ d, 0 < d ∧ d ≤ r ∧ d ≤ s := by
    by_cases v : r ≤ s
    · exact ⟨r,by grind⟩
    exact ⟨s,by grind⟩
  obtain ⟨d,hd,e,f⟩ := small
  refine ⟨d,hd,?_⟩
  intro y m t
  have v := b t; have w := c t; have a := m t
  simp only [window,↓reduceIte]
  grind

theorem inside_iff_body (ok : I.Legal) :
    InteriorD I.body.Region x ↔ frame I true x ∧
      InteriorD (Slices.body (mesh3 K I) (shape I true)) x := by
  constructor
  · intro h
    refine ⟨strict_frame h,?_⟩
    obtain ⟨r,hr,b⟩ := h
    exact ⟨r,hr,fun y m => (raw_body ok (strict_frame (ball_interiorD b y m))).mp (b y m)⟩
  rintro ⟨u,r,hr,b⟩
  obtain ⟨s,hs,c⟩ := frame_open u
  by_cases v : r ≤ s
  · exact ⟨r,hr,fun y m => (raw_body ok (c y (fun i => radius_reduceD (m i) v))).mpr (b y m)⟩
  exact ⟨s,hs,fun y m => (raw_body ok (c y m)).mpr
    (b y (fun i => radius_reduceD (m i) (by grind)))⟩

theorem track_eq (ok : I.Legal) (σ : Bool) :
    tracks (K:=K) I σ = Slices.domain (frame I σ) (mesh3 K I) (shape I σ) σ := by
  unfold tracks
  cases σ
  · rw [Margin.zero_original]
    funext p
    apply propext
    exact ⟨fun h => ⟨h.1,(raw_body ok (σ:=false) h.1).mp h⟩,fun h => (raw_body ok h.1).mpr h.2⟩
  rw [Margin.zero_inside]
  funext p
  exact propext (inside_iff_body ok)

theorem track_grid (I : Instance) (σ : Bool) :
    OnGrid (embedCutsD I.body.diagram.cuts) (tracks (K:=K) I σ) := by
  have h := I.body.diagram.grid (K:=K)
  rw [Program.semantics] at h
  unfold tracks
  cases σ
  · rw [Margin.zero_original]; exact h
  rw [Margin.zero_inside]; exact h.interior

theorem track_poly {y : VecD K 3} (complete : CompleteD K) :
    SameComponentD (tracks I σ) x y ↔ PolyD (tracks I σ) x y :=
  (track_grid I σ).connected_iff_poly complete

end Wiring.Phase.Guards.Front
