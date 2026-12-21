import PhaseSetup

/-! Conversion to the paper's size parameters. Here H counts seams,
so Hs is H+1. The logarithm in volume is floor(log₂(Hs+2))+1. -/
open Unified
namespace Wiring.Phase.Guards.Front.Cost
open Unified.Rails.Endpoint Unified.Rails.Endpoint.Upper
open Wiring.Phase.Slices
variable {I : Instance} {s : Bits.Stream} {n : Nat} {σ : Bool} {F : Rank.Format}
open DAG
variable {m d k : Nat}

def spans (I : Instance) := ((extract I).runs (H I)).length
def depth (I : Instance) := (extract I).D (H I)
def Hs (I : Instance) := H I+1
def volume (I : Instance) :=
  min (Hs I+1) (spans I*(70^depth I*steps (Hs I+2)))

theorem steps_mono (h : n ≤ m) : steps n ≤ steps m := by
  unfold steps
  by_cases e : n=0
  · simp [e]
  exact Nat.succ_le_succ ((Nat.le_log2 (by omega)).mpr (Nat.le_trans (Nat.log2_self_le e) h))

theorem volume_pos (I : Instance) : 0 < volume I := by
  apply Nat.le_min.mpr
  exact ⟨Nat.succ_pos _,Nat.mul_pos (Input.run_count_pos ..)
    (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.succ_pos _))⟩

theorem factor_bound (k d : Nat) (h : 0<k) :
    2*(2*k+281)*70^d+4 ≤ 570*(70^d*k) := by
  have u := Nat.mul_le_mul_right (70^d) (show 2*(2*k+281) + 4 ≤ 570*k by omega)
  have r : 0<70^d := Nat.pow_pos (by decide)
  rw [Nat.add_mul,Nat.mul_right_comm 570,Nat.mul_assoc 570] at u
  omega

def goalCost (I : Instance) := spans I*(2*(2*steps (H I)+281)*70^depth I+4)

theorem goal_bound (I : Instance) :
    goalCost I ≤ 570*(spans I*(70^depth I*steps (Hs I+2))) := by
  have g := factor_bound (steps (H I)) (depth I) (Nat.succ_pos _)
  have v := steps_mono (show H I ≤ Hs I+2 by unfold Hs;omega)
  unfold goalCost
  rw [Nat.mul_left_comm 570]
  exact Nat.mul_le_mul_left _ (Nat.le_trans g (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ v)))

theorem node_volume (I : Instance) : nodeLimit I ≤ 571 * volume I := by
  have e : nodeLimit I = 1+min (2*H I) (goalCost I) := rfl
  have p := volume_pos I
  rw [volume] at p ⊢
  have g := goal_bound I
  unfold Hs at *
  omega

theorem plan_volume (I : Instance) : (plan I).cost ≤ 571 * volume I :=
  Nat.le_trans (plan_spec I).2 (node_volume I)

theorem span_bound (h : readBits3 s = some I) (ok : I.Legal) :
    spans I ≤ runMax s.length := Nat.le_trans (guard_certificate h ok).2.1 (cap_le h ok)

theorem run_bits (n : Nat) : runMax n ≤ 2^(n+n+8) := by
  have z : n+1 ≤ 2^n := Serial.small n
  rw [Nat.pow_add,Nat.pow_add]
  have t := Nat.mul_le_mul_right (2^8) (Nat.mul_le_mul z z)
  apply Nat.le_trans _ t
  unfold runMax
  grind

theorem budget_bits (h : readBits3 s = some I) (ok : I.Legal) :
    goalCost I < 2^(31*s.length+20) := by
  have p := depth_le h ok
  have a : 70^depth I ≤ 2^(28*s.length) := by
    apply Nat.le_trans _ (Nat.pow_le_pow_right (by decide) (show 7*depth I ≤ 28*s.length from by
      unfold depth;omega))
    rw [Nat.pow_mul]; exact Nat.pow_le_pow_left (by decide) _
  have g : steps (H I) ≤ 2^s.length :=
    Nat.le_trans (passes h ok).1 (Serial.small _)
  have v := Nat.le_trans (span_bound h ok) (run_bits _)
  have m := factor_bound (steps (H I)) (depth I) (Nat.succ_pos _)
  have t := Nat.mul_le_mul v (Nat.le_trans m
    (Nat.mul_le_mul (show 570 ≤ 2^10 by decide) (Nat.mul_le_mul a g)))
  rw [← Nat.pow_add,← Nat.pow_add,← Nat.pow_add] at t
  exact Serial.fits t (by omega)

theorem choice_bits (h : readBits3 s = some I) (ok : I.Legal) :
    (Serial.raiseSmall (width s.length) 70 (depth I)).1 = 70^depth I ∧
    (Serial.raiseSmall (width s.length) 70 (depth I)).2 ≤ 1+(4*s.length)*Serial.stepRate (width s.length) := by
  have m : depth I ≤ 4*s.length := depth_le h ok
  have a := Serial.raise70 (n:=depth I) (w:=width s.length) (by unfold width;omega)
    (by unfold width;omega)
  exact ⟨a.1,Nat.le_trans a.2 (Nat.add_le_add_left (Nat.mul_le_mul_right _ m) _)⟩

end Wiring.Phase.Guards.Front.Cost
