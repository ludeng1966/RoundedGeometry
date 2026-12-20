import CriticalLayers.GraphMotion
import CriticalLayers.Homotopy
import CriticalLayers.PhysicalStation
import CriticalLayers.FanPaths

/-! Strong deformation retraction onto the explicitly embedded graph.
At larger radii its edges disappear and the graph is the station set. -/
open Lean.Grind Std RN Unified
namespace CriticalLayers
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
variable {d : Nat}
open Wiring
namespace Station
variable {V J : Type} {n m : Nat} [DecidableEq V] [DecidableEq J]
variable {L : Layout V J n m} {G : Net V J} {i j k : V} {e : J}
variable {x y z : VecD K (n+m+1)} {r t u : K}
namespace Graph

theorem normal_continuous (L : Layout V J n m) (G : Net V J) (r : K) :
    ContinuousD (normal L G r) := by
  intro x e p
  refine ⟨e,p,?_⟩
  intro y h
  unfold BallD
  refine L.coords ?_ ?_ ?_
  · simp only [normal,Layout.at_anchor]; grind
  · intro i; simp only [normal,Layout.at_x]; exact h _
  intro e; simp only [normal,Layout.at_y]; grind

theorem projection_continuous (L : Layout V J n m) (G : Net V J) (r : K) :
    ContinuousD (project L G r) := by
  intro x e p
  refine ⟨e/9,by grind,?_⟩
  intro y near i
  have m : ClosedBallD x (e/9) y := fun j => by have := near j; grind
  have := projection_lipschitz G L r (by grind) m i
  grind

theorem station_graph_equiv (L : Layout V J n m) (G : Net V J) (n0 : 0 ≤ r) (cap : r ≤ 3) :
    Strong 0 1 (SafeMargin (Region L G) r) (Skeleton L G r)
      (twoLegs (normal L G r) (project L G r)) :=
  two_leg_retraction (normal_continuous L G r) (projection_continuous L G r)
    (fun _ => graph_inside n0 cap) (fun _ => project_graph n0)
    (fun _ m => ⟨normal_fixed m,project_fixed m⟩)
    (fun _ m _ l h => first_stage n0 m (segment_affine _ _ l h))
    (fun _ m _ l h => second_stage n0 m (segment_affine _ _ l h))

def PhysicalGraph (L : Layout V J n m) (G : Net V J) (r : K) (z : VecD K (n+m+1)) :=
  Skeleton L G r (relative L G z)

theorem physical_graph (L : Layout V J n m) (G : Net V J) (n0 : 0 ≤ r) (cap : r ≤ 3) :
    Strong 0 1 (SafeMargin (makeProgram L G).Region r) (PhysicalGraph L G r)
      (fun t z => absolute L G (twoLegs (normal L G r) (project L G r) t (relative L G z))) :=
  (station_graph_equiv L G n0 cap).transport ((physical L G).margin r)
    ⟨translation L G,fun z => by rw [PhysicalGraph,rel_abs]⟩

theorem above_graph (gt : rho K G.inside < r) (x : VecD K (n+m+1)) :
    Skeleton L G r x ↔ ∃ i, x = pin K L G.inside i := by
  have eq : level G.inside r = home K G.inside := by unfold level; split <;> grind
  constructor
  · rintro ⟨a,i,j,h,b,_,z⟩
    have e : i=j := by
      rcases h with h|h
      · exact h
      have := h.2
      grind
    subst j
    refine ⟨i,L.ext a.1 ?_ ?_⟩
    · intro k
      simp only [pin,Layout.at_x]
      split
      · next u => rwa [u]
      exact z k (by assumption) (by assumption)
    intro j; rw [a.2,eq]; simp only [pin,Layout.at_y]
  rintro ⟨i,rfl⟩
  refine ⟨⟨rfl,?_⟩,i,i,.inl rfl,?_,?_,?_⟩
  · intro j; simp [eq,pin]
  · simp [pin]
  · intro k; simp only [pin,Layout.at_x]; split <;> grind
  intro k ne _; simp [pin,ne]

/-- A literal two-leg parametrization: oriented legs go from node i
to the bend ij. Room codes represent isolated vertices as well. -/
theorem embedded_legs (h : r ≤ rho K G.inside) (x : VecD K (n+m+1)) :
    Skeleton L G r x ↔ ∃ i j, Eligible G r i j ∧
      ∃ t : K, 0 ≤ t ∧ t ≤ 1 ∧ x = affineD (node K L G.inside i) (bend K L G.inside i j) t := by
  have eq : level G.inside r = hub K G.inside := by rw [level,ite_eq_left h]
  constructor
  · rintro ⟨a,i,j,e,b,range,z⟩
    have := range j
    refine ⟨i,j,e,x (L.X j)/16,by grind,by grind,L.ext ?_ ?_ ?_⟩
    · simp only [affineD,node,bend,Layout.at_anchor]; have := a.1; grind
    · intro k
      simp only [affineD,node,bend,Layout.at_x]
      by_cases ki : k=i
      · subst k; simp only [ite_true,true_or]; grind
      by_cases kj : k=j
      · subst k; simp only [ki,ite_false,or_true,ite_true]; grind
      simp only [ki,kj,or_self,ite_false]
      have := z k ki kj
      grind
    intro w; simp only [affineD,node,bend,Layout.at_y,a.2,eq]; grind
  rintro ⟨i,j,e,t,l,k,rfl⟩
  refine ⟨⟨?_,?_⟩,i,j,e,?_,?_,?_⟩
  · simp only [affineD,node,bend,Layout.at_anchor]; grind
  · intro w; simp only [affineD,node,bend,Layout.at_y,eq]; grind
  · simp only [affineD,node,bend,Layout.at_x,true_or,ite_true]; grind
  · intro w
    simp only [affineD,node,bend,Layout.at_x]
    exact affine_boundsD l k (by grind) (by grind) (by grind) (by grind)
  intro w p q; simp only [affineD,node,bend,Layout.at_x,p,q,ite_false,or_self]; grind

end Graph
end Station
end CriticalLayers
