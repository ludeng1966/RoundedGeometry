import RN32Proof.ComputePins

open Lean.Grind Std
namespace RN
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
variable {d : Nat} {S : VecD K d → Prop} {p q : VecD K d}
variable {V : CutsD Rat d} {a b : VecD Rat d} {f : VecD Rat d → Bool} {u v : Rat}

def computeCandidatesD (V : CutsD Rat d) (f : VecD Rat d → Bool) (a b : VecD Rat d) : List Rat :=
  candidatesD V (pinValueD V f a) (pinValueD V f b)

theorem gap_liftD (V : CutsD Rat d) :
    rawGapsD (embedCutsD (K:=K) V) = (rawGapsD V).map ratLineD := by
  simp only [rawGapsD,embedCutsD,List.map_flatMap,List.flatMap_map,List.map_map,
    Function.comp_def,rat_subD,rat_halfD]

theorem candidates_liftD [DecidableLT K] (V : CutsD Rat d) (u v : Rat) :
    candidatesD (embedCutsD (K:=K) V) (ratLineD u) (ratLineD v) =
      (candidatesD V u v).map ratLineD := by
  have pos : (fun z : Rat => decide (0 < ratLineD (K:=K) z)) =
      (fun z : Rat => decide (0 < z)) := by
    funext z
    simp [rat_positiveD]
  simp only [candidatesD,gap_liftD,List.map_cons,List.filter_map,Function.comp_def,
    rationalLineD.zero,pos]

/-- Exact equality of the full list after rational embedding, including
both pin values. No oracle for either clearance is an input. -/
theorem compute_candidates_exactD [DecidableLT K] (g : OnGrid (embedCutsD V) S)
    (h : RealizesD f S) {c e : K} (pc : ClearanceD S (embedPointD a) c)
    (qe : ClearanceD S (embedPointD b) e) :
    (computeCandidatesD V f a b).map ratLineD = candidatesD (embedCutsD V) c e := by
  rw [computeCandidatesD,← candidates_liftD,compute_clearanceD g h _ pc,
    compute_clearanceD g h _ qe]

theorem computed_candidatesD (complete : CompleteD K) (dim : 0 < d) (box : BoxBoundD S)
    (g : OnGrid (embedCutsD V) S) (h : RealizesD f S)
    (start : ArcD S (embedPointD a) (embedPointD b)) :
    ∃ r ∈ computeCandidatesD V f a b, CriticalD S (embedPointD a) (embedPointD b) (ratLineD r) := by
  classical
  obtain ⟨r,c,e,k,pc,qe,m⟩ := finite_candidatesD complete dim g box start
  rw [← compute_candidates_exactD g h pc qe] at m
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp m
  exact ⟨u,hu,k⟩

end RN
