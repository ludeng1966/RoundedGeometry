import RN32Proof.Bands
import RN32Proof.CompactLimit

open Lean.Grind Std
namespace RN
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
variable {d : Nat} {S : VecD K d → Prop} {p q : VecD K d}
variable {W : CutsD K d}

/-- A polygonal path *with a restriction on every vertex*. Only its legs
are required to lie in S, not all points of their affine extensions. -/
inductive VertexPathD (V S : VecD K d → Prop) : VecD K d → VecD K d → Prop where
  | leg {x y} : V x → V y → (∀ t, 0 ≤ t → t ≤ 1 → S (affineD x y t)) → VertexPathD V S x y
  | rev {x y} : VertexPathD V S x y → VertexPathD V S y x
  | join {x y z} : VertexPathD V S x y → VertexPathD V S y z → VertexPathD V S x z

variable {V : VecD K d → Prop}

omit [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] in
theorem VertexPathD.poly (h : VertexPathD V S p q) : PolyD S p q := by
  induction h with
  | leg _ _ g => exact .leg g
  | rev _ a => exact .rev a
  | join _ _ a b => exact .join a b

omit [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] in
theorem VertexPathD.point (v : V p) (h : S p) : VertexPathD V S p p := by
  refine .leg v v ?_
  intro t _ _
  rwa [show affineD p p t = p by funext i; unfold affineD; grind]

/-- Transport connectivity by a relation. Nearby safe points have mutually
accessible images, *for all choices*. No continuous selection is presupposed. -/
theorem relayD {X : Type} (F : VecD K d → X → Prop) (R : X → X → Prop)
    (sym : ∀ {u v}, R u v → R v u) (trans : ∀ {u v w}, R u v → R v w → R u w)
    (total : ∀ x, S x → ∃ u, F x u)
    (step : ∀ x, S x → ∃ e : K, 0 < e ∧ ∀ y, BallD x e y → S y →
      ∀ u v, F x u → F y v → R u v)
    (hp : S p) (hq : S q) (col : (metricD K d).component S p q)
    {a b : X} (pa : F p a) (qb : F q b) : R a b := by
  classical
  let P := fun x => ∃ u, F x u ∧ R a u
  let f := fun x => if P x then 1 else 0
  have loc : (metricD K d).localColor S f := by
    intro x hx
    obtain ⟨e,he,m⟩ := step x hx
    refine ⟨BallD x e,⟨e,he,fun _ h => h⟩,?_⟩
    intro y hy sy
    have eq : P y ↔ P x := by
      constructor
      · rintro ⟨v,fv,pv⟩
        obtain ⟨u,fu⟩ := total x hx
        exact ⟨u,fu,trans pv (sym (m y hy sy u v fu fv))⟩
      · rintro ⟨u,fu,pu⟩
        obtain ⟨v,fv⟩ := total y sy
        exact ⟨v,fv,trans pu (m y hy sy u v fu fv)⟩
    simp only [f,eq]
  obtain ⟨r,hr,sp⟩ := step p hp
  have p0 : P p := ⟨a,pa,sp p (fun i => by grind) hp a a pa pa⟩
  have q0 : P q := by
    have h := col f loc
    apply Classical.byContradiction
    intro hq'
    simp [f,p0,hq'] at h
  obtain ⟨v,fv,pv⟩ := q0
  obtain ⟨e,he,sq⟩ := step q hq
  exact trans pv (sq q (fun i => by grind) hq v b fv qb)

theorem OnGrid.vertices (g : OnGrid W S) (reps : ∀ x, ∃ v, V v ∧ SameCellD W x v)
    (vp : V p) (vq : V q) (hp : S p) (hq : S q)
    (col : (metricD K d).component S p q) : VertexPathD V S p q := by
  apply relayD (fun x v => V v ∧ SameCellD W x v) (VertexPathD V S)
    (fun a => a.rev) (fun a b => a.join b) (fun x _ => reps x) _ hp hq col
    ⟨vp,SameCellD.refl W p⟩ ⟨vq,SameCellD.refl W q⟩
  intro x hx
  obtain ⟨e,he,h⟩ := cell_nearD W x
  refine ⟨e,he,?_⟩
  rintro y hy sy u v ⟨vu,cu⟩ ⟨vv,cv⟩
  exact .leg vu vv (g.leg ((h y hy).replace cu cv) (g _ _ cu hx) (g _ _ cv sy))

theorem OnGrid.polygon (g : OnGrid W S) (hp : S p) (hq : S q)
    (h : (metricD K d).component S p q) : PolyD S p q :=
  (g.vertices (V:=fun _ => True) (fun x => ⟨x,trivial,SameCellD.refl W x⟩)
    trivial trivial hp hq h).poly

theorem OnGrid.component_poly (g : OnGrid W S) (h : SameComponentD S p q) : PolyD S p q :=
  g.polygon h.ends.1 h.ends.2 h.colours

theorem OnGrid.arc_iff_poly (g : OnGrid W S) (complete : CompleteD K) :
    ArcD S p q ↔ PolyD S p q :=
  ⟨fun h => g.component_poly (h.same complete),fun w => w.arc⟩

theorem OnGrid.connected_iff_poly (g : OnGrid W S) (complete : CompleteD K) :
    SameComponentD S p q ↔ PolyD S p q :=
  ⟨g.component_poly,fun w => w.arc.same complete⟩

end RN
