import RN32Proof.MixedRounding

open Lean.Grind Std
namespace RN.Mixed
set_option exponentiation.threshold 2048
set_option maxRecDepth 8192

/-- The actual rank thresholds at 256 (0x43800000) and 512 (0x44000000
in binary32, 0x4080000000000000 in binary64). Include the boundary itself. -/
theorem single_256 {x : Rat} (l : -256 ≤ x) (h : x ≤ 256) :
    x-1/131072 ≤ single.rn x ∧ single.rn x ≤ x+1/131072 := by
  apply single.half_gap (m:=0x43800000) (by decide) (by decide) _ _ (by decide +kernel)
  · intro j a b
    exact step_bound single (u:=134) (e:=expn (if j < 0 then (j+1).natAbs else j.natAbs))
      (by unfold expn; split <;> omega) (step j) (by decide +kernel)
  · rwa [show single.value (-0x43800000) = -256 by decide +kernel]
  · rwa [show single.value 0x43800000 = 256 by decide +kernel]

theorem single_512 {x : Rat} (l : -512 ≤ x) (h : x ≤ 512) :
    x-1/65536 ≤ single.rn x ∧ single.rn x ≤ x+1/65536 := by
  apply single.half_gap (m:=0x44000000) (by decide) (by decide) _ _ (by decide +kernel)
  · intro j a b
    exact step_bound single (u:=135) (e:=expn (if j < 0 then (j+1).natAbs else j.natAbs))
      (by unfold expn; split <;> omega) (step j) (by decide +kernel)
  · rwa [show single.value (-0x44000000) = -512 by decide +kernel]
  · rwa [show single.value 0x44000000 = 512 by decide +kernel]

theorem double_512 {x : Rat} (l : -512 ≤ x) (h : x ≤ 512) :
    x-1/35184372088832 ≤ double.rn x ∧ double.rn x ≤ x+1/35184372088832 := by
  apply double.half_gap (m:=0x4080000000000000) (by decide) (by decide) _ _ (by decide +kernel)
  · intro j a b
    exact step_bound double (u:=1031) (e:=exponent64 (if j < 0 then (j+1).natAbs else j.natAbs))
      (by unfold exponent64; split <;> omega) (step64 j) (by decide +kernel)
  · rwa [show double.value (-0x4080000000000000) = -512 by decide +kernel]
  · rwa [show double.value 0x4080000000000000 = 512 by decide +kernel]

end RN.Mixed
