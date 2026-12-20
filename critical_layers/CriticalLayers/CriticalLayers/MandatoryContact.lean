import CriticalLayers.EndpointLoss
import CriticalLayers.Observation

/-! Every winning path must contain a disputed tight cube. This is
stronger than exhibiting one path that happens to touch a face. -/
open Lean.Grind Std RN Unified
namespace CriticalLayers
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
variable {d : Nat}
open Unified.Filtration
variable {S T U : VecD K d → Prop} {W : CutsD K d} {p q x y : VecD K d}
variable {a b r s t u v e : K} {c : VecD K d → K}

open Wiring Clipping
variable {P Q : Program d}

def Contact (P Q : Program d) (c : VecD K d → K) (r : K) (x : VecD K d) :=
  c x = r ∧ ∃ y, ClosedBallD x r y ∧ Thin P.diagram y ∧ Face P.diagram y ∧
    P.Region y ∧ ¬ Q.Region y

theorem loss_cube (complete : CompleteD K) (same : Common P.diagram Q.diagram)
    (f : FieldOf P.Region c) (g : FieldOf Q.Region c) (n : 0 ≤ r)
    (yes : SafeMargin P.Region r x) (no : ¬ SafeMargin Q.Region r x) : Contact P Q c r x := by
  have eq := (distance_iff_interior complete f g).mp rfl
  have eq' : InteriorD (P.diagram.Region (K:=K)) = InteriorD Q.diagram.Region := by
    rw [Program.semantics,Program.semantics,eq]
  have diff : Diff (SafeMargin P.diagram.Region r) (SafeMargin Q.diagram.Region r) x := by
    rw [Program.semantics,Program.semantics]
    exact .inl ⟨yes,no⟩
  obtain ⟨_,y,near,thin,face,diff⟩ := different_cube_touches_face same eq' diff
  rw [Program.semantics,Program.semantics] at diff
  have bound := f.closed_bound n yes
  have weak : ¬r < c x := fun lt => no (g.closed_of_lt n lt)
  refine ⟨by grind,y,near,thin,face,yes y near,?_⟩
  exact fun m => diff.elim (fun h => h.2 m) (fun h => h.2 (yes y near))

theorem cannot_avoid (complete : CompleteD K) (same : Common P.diagram Q.diagram)
    (f : FieldOf P.Region c) (g : FieldOf Q.Region c) (n : 0 ≤ r)
    (no : ¬ ArcD (SafeMargin Q.Region r) p q) :
    ¬ ArcD (fun x => SafeMargin P.Region r x ∧ ¬ Contact P Q c r x) p q :=
  fun path => no (path.mono (fun _ m => Classical.byContradiction
    (fun h => m.2 (loss_cube complete same f g n m.1 h))))

namespace Station.Realization
variable {n s w : Nat}
variable {lo hi : VecD Rat (s+1+1)} {pins : Fin n → VecD Rat (s+1+1)}
variable {port : Fin (s+1+1)} {make : Partition n → Program (s+1+1)}
variable {c : VecD K (s+1+1) → K}
variable (h : Realization n s w lo hi pins port make c)
include h

theorem forced_event (complete : CompleteD K) {i j : Fin n} (ne : i ≠ j)
    {U : VecD K (s+1+1) → Prop} {W : CutsD K (s+1+1)}
    (f : FieldOf U c) (grid : OnGrid W U) (box : BoxBoundD U) :
    Collision W (5/2) ∧ CriticalD U (embedPointD (pins i)) (embedPointD (pins j)) (5/2) := by
  let a := Partition.ofMap (fun _ : Fin n => ())
  let b := Partition.diagonal n
  have yes := (h.critical_labels a i j).mpr rfl
  have no := fun m => ne ((h.critical_labels b i j).mp m)
  have l := (h.common a).closed_bound (by grind) (h.safe a i)
  have u := (h.common a).closed_bound (by grind) (h.safe a j)
  have loc := loss_location complete (h.common a) (h.common b) (by grind) yes no f grid box
  exact ⟨loc.resolve_left (by grind) |>.resolve_left (by grind),
    shared_threshold (h.common a) (h.common b) (by grind) yes no f⟩

theorem unavoidable (complete : CompleteD K) {a b : Partition n} {i j : Fin n}
    (yes : a.rel i j) (no : ¬b.rel i j) :
    let p := embedPointD (K:=K) (pins i)
    let q := embedPointD (K:=K) (pins j)
    ArcD (SafeMargin (make a).Region (5/2)) p q ∧
    ¬ ArcD (fun x => SafeMargin (make a).Region (5/2) x ∧
      ¬ Contact (make a) (make b) c (5/2) x) p q := by
  have m := h.summary complete a b
  exact ⟨(h.critical_labels a i j).mpr yes,
    cannot_avoid complete ⟨m.1,m.2.1,m.2.2.1⟩ (h.common a) (h.common b) (by grind)
      (fun t => no ((h.critical_labels b i j).mp t))⟩

end Station.Realization
end CriticalLayers
