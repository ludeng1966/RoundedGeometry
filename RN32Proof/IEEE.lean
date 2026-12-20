import RN32Proof.RationalBase
import RN32Proof.EndToEnd
open Lean.Grind Std
namespace RN
attribute [local instance] Semiring.natCast Ring.intCast
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]

theorem dyadic_orderD : EmbedD (dyadicD (K:=K)) := by
  have pow (n : Nat) : 0 < (2:K)^n := by
    induction n with
    | zero => rw [Semiring.pow_zero]; grind
    | succ n ih => rw [Semiring.pow_succ];exact OrderedRing.mul_pos ih (by grind)
  intro i j h
  have a := OrderedRing.pos_intCast_of_pos (R:=K) (j-i) (by omega)
  rw [Ring.intCast_sub] at a
  have t := OrderedRing.mul_pos a (Field.IsOrdered.inv_pos_iff.mpr (pow 1074))
  rw [subMulD] at t
  unfold dyadicD; grind

theorem dyadic_wallD (i : Int) :
    wallAxisD (dyadicD (K:=K)) (2*i+1) =
      (dyadicD (q i*scale) + dyadicD (q (i+1)*scale))/2 := by
  unfold wallAxisD; rw [mesh_wallD]
  have eq : (wall i : K)+(wall i : K) = (↑(q i*scale) : K) + (↑(q (i+1)*scale) : K) := by
    rw [← Ring.intCast_add,← Ring.intCast_add,show wall i+wall i = 2*wall i by omega,scale_mulD,
      wall2,Int.add_mul]
  unfold dyadicD
  have t := congrArg (fun a : K => a*((2:K)^1074)⁻¹) eq
  have dist (a b c : K) : (a+b)*c = a*c+b*c := by grind
  rw [dist,dist] at t;grind

theorem ieee_euclidean_soundness (complete : CompleteD K) {stmt dag : String} {r : Result}
    (ok : checkDAGPure stmt dag = .ok r) :
    dag.startsWith (digest stmt ++ "\n" ++ stmt) = true ∧
    ∃ s, parseAll statement stmt = .ok s ∧
      ComponentsD (PhysicalD s (dyadicD (K:=K))) r.totalComponents ∧
      ComponentsD (InteriorD (PhysicalD s (dyadicD (K:=K)))) r.openComponents ∧
      (r.sameTotal = true ↔ ReachableD s (dyadicD (K:=K)) false) ∧
      (r.sameOpen = true ↔ ReachableD s (dyadicD (K:=K)) true) :=
  dag_euclidean_soundness complete dyadic_orderD ok
end RN