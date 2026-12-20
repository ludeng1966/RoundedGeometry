import QuantifierPillars
import DualRailCount

namespace EightRows

-- These are exact coordinate and counting obligations.  The premise on the
-- component drop in parity_cancel is supplied by the geometric proof.
theorem translation_gap (n m : Int) :
    let H := 16 * (n + 2)
    let bottom := -8 * m - 6
    let shift := H + 8 * m + 40
    shift % 2 = 0 ∧ bottom + shift - H = 34 ∧
    (∀ a b : Int, a ≤ H → bottom ≤ b → a + 34 ≤ b + shift) := by
  dsimp
  refine ⟨by omega, by omega, ?_⟩
  intro a b ha hb
  omega

theorem last_lane (m : Int) :
    (-8 - 8 * (m - 1) - 6 = -8 * m - 6) ∧
    ∀ c j : Int, 0 ≤ c → c < m → 0 ≤ j → j ≤ 3 →
      -8 * m - 6 ≤ -8 - 8 * c - 2 * j ∧ -8 - 8 * c - 2 * j ≤ -8 := by
  refine ⟨by omega, ?_⟩
  intro c j hc hcm hj hjm
  omega

theorem parity_cancel (source filled : Nat) (value : Bool)
    (drop : source = filled + (if value then 0 else 1)) :
    (source + filled) % 2 = (if value then 0 else 1) := by
  cases value <;> simp at * <;> omega

theorem selector (k a r : Int) :
    (-1 < k + 4*a - 4*r - 2 ∧ k + 4*a - 4*r - 2 < 1) ↔
    (∃ l : Int, k = 4*l + 2 ∧ a = r-l) := by
  constructor
  · intro h
    exact ⟨r-a,by omega⟩
  · rintro ⟨l, _, _⟩
    omega

theorem four_sections (u v i : Int) :
    (Pillar.inZBand u v (-1) i ↔ u+1 ≤ i ∧ i ≤ v) ∧
    (Pillar.inZBand u v 0 i ↔ u ≤ i ∧ i ≤ v) ∧
    (Pillar.inZBand u v 1 i ↔ u ≤ i ∧ i ≤ v-1) ∧
    (Pillar.inZBand u v 2 i ↔ u ≤ i ∧ i ≤ v-1) := by
  unfold Pillar.inZBand
  omega

-- At the seam from residue +2 to residue -1 the row origin changes by one.
theorem wrap_seam (u v i : Int) :
    Pillar.inZBand u v 2 i ↔ Pillar.inZBand u v (-1) (i+1) := by
  unfold Pillar.inZBand
  omega

theorem serial_pillars (r a d : Int) (h : -1 ≤ d ∧ d ≤ 1) :
    (4*a+d < 1 ↔ a ≤ (if d = 1 then -1 else 0)) ∧
    (-1 < 4*(a-r)+d ↔ r + (if d = -1 then 1 else 0) ≤ a) := by
  split <;> split <;> omega

def failures (xs : List Nat) : Nat := xs.sum
def intact (xs : List Nat) : Nat := (xs.filter (· == 0)).length
def islands (xs : List Nat) : Nat := (xs.map (fun v => v-1)).sum

theorem islands_count (xs : List Nat) :
    islands xs + xs.length = failures xs + intact xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    unfold failures intact islands at *
    cases x <;> simp at * <;> omega

theorem doubled_readout (xs : List Nat) :
    let c := 2 + 2 * islands xs - (if intact xs > 0 then 1 else 0)
    (c + 2 * xs.length + 1 - (2 + 2 * failures xs)) / 2 = intact xs := by
  have h := islands_count xs
  have g := Rail.recover (intact xs)
  dsimp
  split <;> omega

end EightRows
