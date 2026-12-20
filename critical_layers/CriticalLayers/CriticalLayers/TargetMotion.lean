import RN32Proof.WallMotion

/-! A source key is chosen before the target radius is read.
All target radii are allowed, even when walls coincide or reverse order. -/
open Lean.Grind Std RN
namespace CriticalLayers
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
variable {d : Nat}

variable {W : CutsD K d} {s t u v e : K}

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] in
theorem key_affine (k : PL.Key (K × Bool) K) (u v t : K) :
    PL.atKey (sweepD (u+t*(v-u))) k =
      PL.atKey (sweepD u) k + t*(PL.atKey (sweepD v) k - PL.atKey (sweepD u) k) := by
  cases k <;> simp only [PL.atKey,sweepD] <;> (repeat' first | split) <;> grind

theorem motion_target_affine (W : CutsD K d) (s u v t : K) (x : VecD K d) :
    motionD W s (u+t*(v-u)) x = affineD (motionD W s u x) (motionD W s v x) t := by
  funext i
  exact key_affine _ _ _ _

theorem motion_extrapolate (W : CutsD K d) (s u v : K) (x : VecD K d) (i : Fin d) :
    motionD W s v x i = 2 * motionD W s ((u+v)/2) x i - motionD W s u x i := by
  have h := congrFun (motion_target_affine W s u v (1/2) x) i
  rw [show u+1/2*(v-u) = (u+v)/2 by grind] at h
  unfold affineD at h
  grind

theorem key_control {L : List (K × Bool)} {k : PL.Key (K × Bool) K}
    (valid : PL.Valid L (sweepD s) k) (lo : u-e ≤ v) (hi : v ≤ u+e) :
    PL.atKey (sweepD u) k - e ≤ PL.atKey (sweepD v) k ∧
      PL.atKey (sweepD v) k ≤ PL.atKey (sweepD u) k + e := by
  have dis (i : K × Bool) : sweepD u i - e ≤ sweepD v i ∧ sweepD v i ≤ sweepD u i + e := by
    unfold sweepD
    split <;> grind
  cases k with
  | lone => unfold PL.atKey; grind
  | hit i => exact dis i
  | left i t | right i t => have := dis i; unfold PL.atKey; grind
  | gap i j t =>
    obtain ⟨_,_,_,l,h,_⟩ := valid
    have := dis i
    have := dis j
    have bound := affine_boundsD (x:=sweepD v i-sweepD u i) (y:=sweepD v j-sweepD u j)
      (a:= -e) (b:=e) (t:=t) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind)
    rw [show sweepD v i-sweepD u i+t*(sweepD v j-sweepD u j-(sweepD v i-sweepD u i)) =
      (sweepD v i+t*(sweepD v j-sweepD v i))-(sweepD u i+t*(sweepD u j-sweepD u i))
      by grind] at bound
    unfold PL.atKey
    grind

theorem motion_target_bound (W : CutsD K d) (s : K) (x : VecD K d)
    (lo : u-e ≤ v) (hi : v ≤ u+e) :
    ClosedBallD (motionD W s u x) e (motionD W s v x) := by
  intro i
  exact key_control (Classical.choose_spec (PL.encode (wallTagsD (W i)) (sweepD s) (x i))).1 lo hi

theorem motion_bound (W : CutsD K d) (x : VecD K d) (le : s ≤ t) :
    ClosedBallD x (t-s) (motionD W s t x) := by
  have h := motion_target_bound W s x (u:=s) (v:=t) (e:=t-s) (by grind) (by grind)
  rwa [motion_idD] at h

theorem motion_to_endpoint_comp (a : AlignedD W s u)
    (m : AlignedD W u ((u+v)/2)) (x : VecD K d) :
    motionD W u v (motionD W s u x) = motionD W s v x := by
  funext i
  rw [motion_extrapolate W u u v, motion_extrapolate W s u v, a.comp m, motion_idD]

end CriticalLayers
