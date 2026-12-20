import Unified.AxisCuts
import Unified.Memo

/-!
A diagram is a bounded real box with an independent format on every axis,
followed by an arbitrary decidable relation on its rounded finite inputs.
No separability or convexity assumption on that relation is needed.
-/
open Lean.Grind Std
namespace Unified
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
open RN Wiring
variable {d : Nat}

structure Diagram (d : Nat) where
  input : Fin d → Rank.Format
  lo : VecD Rat d
  hi : VecD Rat d
  accept : VecD Int d → Bool

namespace Diagram
def Region (g : Diagram d) (x : VecD K d) :=
  (∀ i, ratLineD (g.lo i) ≤ x i ∧ x i ≤ ratLineD (g.hi i)) ∧
  ∃ v : VecD Int d, (∀ i, Frame.Rounds (unitOf K (g.input i)) (g.input i) (x i) (v i)) ∧
    g.accept v = true

def cuts (g : Diagram d) : CutsD Rat d := fun i => axisCuts (g.input i) (g.lo i) (g.hi i)

def test (g : Diagram d) (x : VecD Rat d) : Bool :=
  withMemo (fun i => index (g.input i) (x i)) fun v =>
  decide (∀ i, g.lo i ≤ x i ∧ x i ≤ g.hi i) &&
    (List.finRange d).all (fun i => finite (g.input i) (v i)) && g.accept v

def solve (g : Diagram d) (p q : VecD Rat d) := prepared g.cuts g.test p q

omit [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] in
theorem bounded (g : Diagram d) : BoxBoundD (g.Region (K:=K)) :=
  ⟨embedPointD g.lo, embedPointD g.hi, fun _ h => h.1⟩

theorem grid (g : Diagram d) : OnGrid (embedCutsD g.cuts) (g.Region (K:=K)) := by
  rintro x y same ⟨box,v,r,h⟩
  have a (i : Fin d) := same_round (F:=g.input i) (l:=g.lo i) (h:=g.hi i)
    (same i) (box i)
  exact ⟨fun i => (a i).1,v,fun i => (a i).2 _ (r i),h⟩

theorem realizes (g : Diagram d) : RealizesD g.test (g.Region (K:=K)) := by
  intro a
  let w := fun i => extended (g.input i) (a i)
  simp only [test,withMemo_eq,index_eq,Region,embedPointD,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
    List.mem_finRange,true_implies,rationalLineD.order]
  constructor
  · rintro ⟨⟨box,f⟩,h⟩
    refine ⟨box,w,fun i => ?_,h⟩
    have j := (finite_iff ..).mp (f i)
    exact ⟨j,(extended_iff j).mp rfl⟩
  rintro ⟨box,v,r,h⟩
  have eq : w = v := funext fun i => (extended_iff (r i).1).mpr (r i).2
  change ((_ ∧ ∀ i, finite (g.input i) (w i) = true) ∧ g.accept w = true)
  rw [eq]
  exact ⟨⟨box,fun i => (finite_iff ..).mpr (r i).1⟩,h⟩

theorem correct (complete : CompleteD K) (dim : 0 < d) (g : Diagram d) (a b : VecD Rat d) :
    AnswerSpecD (g.Region (K:=K)) (embedPointD a) (embedPointD b) (g.solve a b) := by
  rw [solve,prepared_eq,cached_eqD (g.grid (K:=K)) g.realizes]
  exact solve_correctD complete dim g.bounded g.grid g.realizes a b

theorem spectrum (complete : CompleteD K) (dim : 0 < d) (g : Diagram d)
    (a b : VecD Rat d) (e : K) :
    (0 ≤ e ∧ ArcD (SafeMargin g.Region e) (embedPointD a) (embedPointD b)) ↔
      reportsD (g.solve a b) e :=
  (g.correct complete dim a b).spectrum e

end Diagram
end Unified
