namespace VoxelBinning
-- 1/1600 m ticks; two adjacent representable steps form a period.
def rounded (x : Nat) : Nat :=
  let q := (x+50)/100
  if x%100 == 50 && q%2 == 1 then q-1 else q
theorem repeatTwo (x : Nat) : rounded (x+200) = rounded x + 2 := by
  simp only [rounded, Bool.and_eq_true, beq_iff_eq]
  split <;> split <;> omega
def residues : List Nat := [64,4,68,68,32,24,16,44,28,36,28,24,40,36,36,52]
def cloudBad (x : Nat) := residues.any fun r =>
  !(rounded x ≤ rounded (x+2*r) && rounded (x+2*r) < rounded x+2)
theorem periodBad (x : Nat) : cloudBad (x+200) = cloudBad x := by
  unfold cloudBad
  congr 1
  funext r
  rw [Nat.add_right_comm x 200 (2*r),repeatTwo,repeatTwo]
  simp
set_option maxRecDepth 10000
set_option maxHeartbeats 0
theorem rigidWitness : cloudBad 14 = true := by decide +kernel
theorem rigidMeasure :
    ((List.range 100).filter fun i => cloudBad (2*i+1)).length * 16 * 25 = 18 * 800 := by
  decide +kernel
-- Scaled local voxel position: z/100; y/2^32 is its perturbed value.
theorem voxelFloor (z y : Int) (exact : z%100 = 0 → 100*y = 4294967296*z)
    (lo : -26214400 ≤ 100*y - 4294967296*z) (hi : 100*y - 4294967296*z ≤ 26214400) :
    y / 4294967296 = z / 100 := by
  by_cases h : z%100 = 0
  · have := exact h
    omega
  · omega
-- The two half-step ties go to opposite ends of their adjacent cells.
def guiIndex (x : Nat) := if x ≤ 16 then 0 else if x < 48 then 1 else 2
theorem guiIslands (x : Nat) (_hx : x < 64) :
    guiIndex (x+2) ≠ guiIndex x ↔ (14 < x ∧ x ≤ 16) ∨ (46 ≤ x ∧ x < 48) := by
  unfold guiIndex
  grind
end VoxelBinning
