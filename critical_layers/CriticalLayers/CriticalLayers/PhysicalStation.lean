import CriticalLayers.ProgramRegion
import CriticalLayers.StationPaths
import CriticalLayers.Isometry

/-! The graph theorem now applies directly to the physical program. -/
open Lean.Grind Std RN Unified
namespace CriticalLayers
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
variable {d : Nat}
open Wiring
namespace Station
variable {V J : Type} {n m : Nat} [DecidableEq V] [DecidableEq J]
variable {L : Layout V J n m} {G : Net V J} {i j k : V} {e : J}
variable {x y z : VecD K (n+m+1)} {r t u : K}
open Margin Quotients

omit [DecidableEq V] [DecidableEq J] in
theorem translation (L : Layout V J n m) (G : Net V J) :
    Isometry (absolute (K:=K) L G) (relative L G) := by
  refine ⟨rel_abs L G,abs_rel L G,?_,?_⟩
  · intro x y r
    unfold ClosedBallD absolute
    exact forall_congr' fun _ => by grind
  intro x y r
  unfold BallD absolute
  exact forall_congr' fun _ => by grind

theorem physical (L : Layout V J n m) (G : Net V J) :
    Matches (Region L G) (makeProgram L G).Region (absolute (K:=K) L G) (relative L G) :=
  ⟨translation L G,fun x => (region_iff L G x).symm⟩

theorem physical_erosion (L : Layout V J n m) (G : Net V J) (n0 : 0 ≤ r) :
    SafeMargin (makeProgram L G).Region r (absolute L G x) ↔ InBox L G.inside r x ∧ Body L G r x :=
  (((physical L G).margin r).map x).symm.trans (erosion_iff n0)

theorem physical_path (complete : CompleteD K) (n0 : 0 ≤ r)
    (L : Layout V J n m) (G : Net V J) (i j : V) :
    ArcD (SafeMargin (makeProgram L G).Region r)
      (embedPointD (probe L G i)) (embedPointD (probe L G j)) ↔ r ≤ 3 ∧ Linked G r i j := by
  rw [embed_probe,embed_probe,← ((physical L G).margin r).arc]
  exact station_arc complete n0 L G i j

theorem physical_safe (n0 : 0 ≤ r) (L : Layout V J n m) (G : Net V J) (i : V) :
    SafeMargin (makeProgram L G).Region r (embedPointD (probe L G i)) ↔ r ≤ 3 := by
  rw [embed_probe,← ((physical L G).margin r).map]
  exact ⟨radius_cap n0,fun cap => pin_safe n0 cap L G i⟩

theorem actual_count (complete : CompleteD K) (n0 : 0 ≤ r) (cap : r ≤ 3)
    (L : Layout V J n m) (G : Net V J) (k : Nat) :
    Components (SafeMargin (makeProgram L G).Region r) k ↔ Count (fun _ => True) (Linked G r) k :=
  ((physical L G).margin r).counts.symm.trans (station_count complete n0 cap L G k)

theorem program_grid {d : Nat} (P : Program d) :
    OnGrid (embedCutsD (K:=K) P.diagram.cuts) P.Region := by
  rw [← P.semantics]
  exact P.diagram.grid

theorem program_bound {d : Nat} (P : Program d) : BoxBoundD (P.Region (K:=K)) := by
  rw [← P.semantics]
  exact P.diagram.bounded

theorem program_test {d : Nat} (P : Program d) : RealizesD P.diagram.test (P.Region (K:=K)) := by
  rw [← P.semantics]
  exact P.diagram.realizes

end Station
end CriticalLayers
