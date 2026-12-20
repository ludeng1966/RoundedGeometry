import Unified.PromiseSideTests

/-! Indexed reachability for the two tests of the promise. The nodes,
edges and depth do not change. Only the local membership oracle changes. -/
open Lean.Grind Std RN
namespace Unified
namespace Rails
namespace Endpoint
namespace Classify
open Wiring Bits Upper
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
variable {I : Instance} {s : Stream} {a b : VecD Rat 3} {i j d : Nat}

def accepted (q : Bool) (I : Instance) := (vertices I).filter (sideCheck q I.body)
def query (q : Bool) (I : Instance) (K : Type) [LE K] [LT K] [Field K] :=
  ArcD (sideRegion q I.body) (embedPointD (K:=K) I.source) (embedPointD I.target)

theorem side_sq (complete : CompleteD K) (q : Bool) (I : Instance)
    (size : (vertices I).length ≤ 2^d) :
    Sq (accepted q I) (edge I) d I.source I.target ↔ query q I K := by
  let S := sideRegion q I.body (K:=K)
  have g := side_grid q I.body (K:=K)
  have r := side_correct q I.body (K:=K)
  have ok (x) (m : x ∈ accepted q I) : S (embedPointD x) :=
    (r x).mp (List.mem_filter.mp m).2
  constructor
  · intro h
    refine PolyD.arc (h.sound (R:=fun x y => PolyD S (embedPointD x) (embedPointD y))
      (fun x m => .point (ok x m)) ?_ (fun a b => .join a b))
    exact fun x m y n t => adjacent_legD g x y (ok x m) (ok y n) t
  intro path
  have total (x) (sx : S x) :
      ∃ z ∈ accepted q I, SameCellD (embedCutsD (walls I.body)) x (embedPointD z) := by
    obtain ⟨z,m,c⟩ := rational_sampleD (walls I.body) x
    exact ⟨z,List.mem_filter.mpr ⟨by simp [vertices,m],(r z).mpr (g _ _ c sx)⟩,c⟩
  have ma : I.source ∈ accepted q I :=
    List.mem_filter.mpr ⟨by simp [vertices],(r _).mpr path.ends.1⟩
  have mb : I.target ∈ accepted q I :=
    List.mem_filter.mpr ⟨by simp [vertices],(r _).mpr path.ends.2⟩
  exact flood_sq ((visit_classD complete g _ ok total ma mb).mpr path)
    ma (Nat.le_trans (List.length_filter_le _ _) size)

def short (q : Bool) (I : Instance) (i j : Nat) :=
  let a := (nodes I).fetch i
  let b := (nodes I).fetch j
  sideCheck q I.body a && sideCheck q I.body b &&
    (decide (∀ k, a k=b k) || incidence I.body a b)

def path (q : Bool) (I : Instance) : Nat → Nat → Nat → Bool
  | 0, i, j => short q I i j
  | d+1, i, j => someIndex (fun k => path q I d i k && path q I d k j) (nodes I).size

theorem allowed_iff (q : Bool) (m : i < (nodes I).size) :
    sideCheck q I.body ((nodes I).fetch i) = true ↔ (nodes I).fetch i ∈ accepted q I := by
  rw [accepted,List.mem_filter,and_iff_right ((nodes_spec I).has m)]

theorem path_iff (q : Bool) (hi : i < (nodes I).size) (hj : j < (nodes I).size) :
    path q I d i j = true ↔ Sq (accepted q I) (edge I) d ((nodes I).fetch i) ((nodes I).fetch j) := by
  induction d generalizing i j with
  | zero =>
    have eq : (∀ k, (nodes I).fetch i k = (nodes I).fetch j k) ↔
        (nodes I).fetch i = (nodes I).fetch j := ⟨funext,congrFun⟩
    simp only [path,short,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,eq,
      incidence_eq,allowed_iff q hi,allowed_iff q hj,Sq,and_assoc]
  | succ d ih =>
    rw [path,some_iff,Sq]
    constructor
    · rintro ⟨k,hk,e⟩
      obtain ⟨a,b⟩ := Bool.and_eq_true _ _ |>.mp e
      have g := (ih hi hk).mp a
      exact ⟨_,g.ends.2,g,(ih hk hj).mp b⟩
    rintro ⟨m,mem,l,r⟩
    obtain ⟨k,hk,rfl⟩ := ((nodes_spec I).2 m).mp (List.mem_filter.mp mem).1
    exact ⟨_,hk,Bool.and_eq_true_iff.mpr ⟨(ih hi hk).mpr l,(ih hk hj).mpr r⟩⟩

def side (q : Bool) (s : Stream) : Bool :=
  match readBits3 s with
  | none => false
  | some I => path q I (depthBound s.length) 0 1

theorem side_eq (complete : CompleteD K) (q : Bool) (h : readBits3 s = some I) :
    side q s = true ↔ query q I K := by
  have l : 0 < (nodes I).size := by simp [nodes,View.cons]
  have r : 1 < (nodes I).size := by simp [nodes,View.cons]
  rw [side,h]
  change path q I (depthBound s.length) 0 1 = true ↔ _
  rw [path_iff q l r]
  exact side_sq complete q I (graph_count I (read_charge h))

theorem test_below (complete : CompleteD K) (h : readBits3 s = some I) :
    side false s = true ↔ Below I K := side_eq complete false h

theorem test_above (complete : CompleteD K) (h : readBits3 s = some I) :
    side true s = true ↔ Above I K := side_eq complete true h

end Classify


end Endpoint
end Rails
end Unified
