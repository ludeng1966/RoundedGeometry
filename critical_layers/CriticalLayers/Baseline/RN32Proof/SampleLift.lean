import RN32Proof.PinOffsets
import RN32Proof.RationalCells

open Lean.Grind Std
namespace RN
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
variable {d : Nat} {S : VecD K d → Prop} {p q : VecD K d}
variable {V : CutsD Rat d} {a b : VecD Rat d} {f : VecD Rat d → Bool} {u v : Rat}

def embedPointD (a : VecD Rat d) : VecD K d := fun i => ratLineD (a i)
def embedCutsD (V : CutsD Rat d) : CutsD K d := fun i => (V i).map ratLineD
def RealizesD (f : VecD Rat d → Bool) (S : VecD K d → Prop) :=
  ∀ a, f a = true ↔ S (embedPointD a)

attribute [local instance] Semiring.natCast Ring.intCast
theorem rat_oneD : ratLineD (K:=K) 1 = 1 := by
  have t := ratClearD (K:=K) 1
  rw [show (1:Rat).num = 1 by rfl, show ((1:Rat).den : Int) = 1 by rfl,
      Ring.intCast_one,Semiring.mul_one] at t
  exact t

theorem rat_ltD (u v : Rat) : ratLineD (K:=K) u < ratLineD v ↔ u < v := by
  have := (rationalLineD (K:=K)).order v u
  grind

theorem sample_liftD (l : List Rat) :
    samplesD (l.map (ratLineD (K:=K))) = (samplesD l).map ratLineD := by
  simp only [samplesD,List.map_cons,List.map_append,List.map_map,List.flatMap_map,
    List.map_flatMap,Function.comp_def,rat_subD,rat_halfD,← rationalLineD.add,
    rationalLineD.zero,rat_oneD]

theorem sample_preimageD (V : CutsD Rat d) {x : VecD K d}
    (h : x ∈ samplePointsD (embedCutsD V)) :
    ∃ y ∈ samplePointsD V, embedPointD y = x := by
  have ex (i) : ∃ v ∈ samplesD (V i), ratLineD v = x i := by
    have m : x i ∈ samplesD ((V i).map ratLineD) := (tuples_memD _ _).mp h i
    rw [sample_liftD] at m
    exact List.mem_map.mp m
  exact ⟨fun i => Classical.choose (ex i),
    (tuples_memD _ _).mpr (fun i => (Classical.choose_spec (ex i)).1),
    funext fun i => (Classical.choose_spec (ex i)).2⟩

theorem rational_sampleD (V : CutsD Rat d) (x : VecD K d) :
    ∃ y ∈ samplePointsD V, SameCellD (embedCutsD V) x (embedPointD y) := by
  obtain ⟨z,hz,h⟩ := sample_cellD (embedCutsD V) x
  obtain ⟨y,hy,rfl⟩ := sample_preimageD V hz
  exact ⟨y,hy,h⟩

theorem ball_liftD (a b : VecD Rat d) (u : Rat) :
    BallD (embedPointD (K:=K) a) (ratLineD u) (embedPointD b) ↔ BallD a u b := by
  simp only [BallD,embedPointD,← rat_subD,rationalLineD.add,rat_ltD]

theorem closed_liftD (a b : VecD Rat d) (u : Rat) :
    ClosedBallD (embedPointD (K:=K) a) (ratLineD u) (embedPointD b) ↔ ClosedBallD a u b := by
  simp only [ClosedBallD,embedPointD,← rat_subD,rationalLineD.add,rationalLineD.order]

end RN
