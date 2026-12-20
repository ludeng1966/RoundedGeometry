import Unified.Diagram

/-!
A union of conjunctions of rounded pair-sum tests. Both inputs and
the result can use different precisions. The program has one rounding
of each real coordinate and one rounding after the exact sum.
-/
open Lean.Grind Std
namespace Unified
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
open RN Wiring
variable {d : Nat}

structure Gate (d : Nat) where
  a : Fin d
  b : Fin d
  output : Rank.Format
  lo : Int
  hi : Int

structure Program (d : Nat) where
  input : Fin d → Rank.Format
  lo : VecD Rat d
  hi : VecD Rat d
  words : List (List (Gate d))

namespace Gate
def Pass (g : Gate d) (x : VecD K d) :=
  ∃ j, Frame.Rounds (unitOf K g.output) g.output (x g.a + x g.b) j ∧
    g.lo ≤ j ∧ j ≤ g.hi

def eval (F : Fin d → Rank.Format) (g : Gate d) (v : VecD Int d) : Bool :=
  let z := value (F g.a) (v g.a) + value (F g.b) (v g.b)
  match exactRound g.output z with
  | none => false
  | some j => decide (g.lo ≤ j ∧ j ≤ g.hi)

def centres (K : Type) [Field K] (F : Fin d → Rank.Format) (v : VecD Int d) : VecD K d :=
  fun i => RealAxis.centre (unitOf K (F i)) (F i) (v i)

theorem eval_iff (F : Fin d → Rank.Format) (g : Gate d) (v : VecD Int d) :
    eval F g v = true ↔ g.Pass (centres K F v) := by
  simp only [Pass,centres,← lift_value,rationalLineD.add,← round_iff (K:=K),eval,exact_round]
  split
  · rename_i e
    simp [e]
  · rename_i k e
    simp [e]

end Gate

namespace Program
def diagram (p : Program d) : Diagram d :=
  ⟨p.input,p.lo,p.hi,fun v => p.words.any fun w => w.all fun g => g.eval p.input v⟩

def Region (p : Program d) (x : VecD K d) :=
  (∀ i, ratLineD (p.lo i) ≤ x i ∧ x i ≤ ratLineD (p.hi i)) ∧
  ∃ v : VecD Int d, (∀ i, Frame.Rounds (unitOf K (p.input i)) (p.input i) (x i) (v i)) ∧
    ∃ w ∈ p.words, ∀ g ∈ w, g.Pass (Gate.centres K p.input v)

theorem semantics (p : Program d) : p.diagram.Region (K:=K) = p.Region := by
  funext x
  simp only [diagram,Diagram.Region,List.any_eq_true,List.all_eq_true,Gate.eval_iff (K:=K),Region]

theorem correct (complete : CompleteD K) (dim : 0 < d) (p : Program d) (a b : VecD Rat d) :
    AnswerSpecD (p.Region (K:=K)) (embedPointD a) (embedPointD b) (p.diagram.solve a b) := by
  rw [← semantics]
  exact p.diagram.correct complete dim a b

theorem spectrum (complete : CompleteD K) (dim : 0 < d) (p : Program d)
    (a b : VecD Rat d) (e : K) :
    (0 ≤ e ∧ ArcD (SafeMargin p.Region e) (embedPointD a) (embedPointD b)) ↔
      reportsD (p.diagram.solve a b) e :=
  (p.correct complete dim a b).spectrum e

end Program
end Unified
