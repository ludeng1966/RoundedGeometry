namespace Pillar

-- All distances and all row indices are signed, including below the leaf.
def scale (i : Nat) : Int := 16 * (8 ^ i)
def mag (x : Int) : Int := x.natAbs
def inBlock (i : Nat) (a k : Int) : Prop :=
  mag (k - a * scale i) < scale i / 2
def inZBand (u v δ m : Int) : Prop :=
  4 * u - 1 < 4 * m + δ ∧ 4 * m + δ < 4 * v + 1
def branchOne (i : Nat) (k : Int) : Prop :=
  ∃ a : Int, mag (k - a * scale (i + 1)) < 2 * scale i

theorem scale_mod (i : Nat) :
    16 ∣ scale i ∧ 2 ∣ (scale i / 2) ∧ 16 ≤ scale i := by
  have hp : 0 < (8 : Int) ^ i := Int.pow_pos (by decide)
  unfold scale
  omega

theorem scale_step (i : Nat) : scale (i + 1) = 8 * scale i := by
  unfold scale
  rw [Int.pow_succ]
  grind

theorem spaced {a b d : Int} (hd : 0 ≤ d) (h : a < b) :
    a * d + d ≤ b * d := by
  have hmul := Int.mul_le_mul_of_nonneg_right (show a + 1 ≤ b by omega) hd
  rwa [Int.add_mul, Int.one_mul] at hmul

theorem same_block {i : Nat} {a b k : Int}
    (ha : inBlock i a k) (hb : inBlock i b k) : a = b := by
  have hd : 0 ≤ scale i := Int.le_trans (by decide) (scale_mod i).2.2
  unfold inBlock mag at ha hb
  rcases (show a < b ∨ a = b ∨ b < a by omega) with h | h | h
  · have := spaced hd h
    omega
  · exact h
  · have := spaced hd h
    omega

theorem block_gap (i : Nat) (a : Int) :
    let gap := a * scale i + scale i / 2
    ¬ inBlock i a gap ∧ ¬ inBlock i (a + 1) gap ∧
      ∀ k k' : Int, inBlock i a k → inBlock i (a + 1) k' → k + 2 ≤ k' := by
  have hd := scale_mod i
  simp only [inBlock, mag, Int.add_mul, Int.one_mul]
  refine ⟨by omega, by omega, ?_⟩
  intro k k' hk hk'
  omega

-- The common interval starts at u+1 and contains at least its first seven ranks.
theorem zband_seam_overlap (u v δ₁ δ₂ : Int) (huv : u + 8 ≤ v)
    (h₁ : δ₁ ∈ [-1, 0, 1, 2]) (h₂ : δ₂ ∈ [-1, 0, 1, 2]) :
    u + 1 + 6 ≤ v - 1 ∧
    ∀ m : Int, u + 1 ≤ m ∧ m ≤ v - 1 →
      inZBand u v δ₁ m ∧ inZBand u v δ₂ m := by
  simp at h₁ h₂
  refine ⟨by omega, ?_⟩
  intro m hm
  unfold inZBand
  omega

theorem zband_neighbor_subset (u v δ m : Int) (h : δ ∈ [-1, 0, 1]) :
    (inZBand u v δ m → inZBand u v 0 m) ∧
    (inZBand u v 0 m ↔ u ≤ m ∧ m ≤ v) ∧
    (inZBand u v (-1) m ↔ u + 1 ≤ m ∧ m ≤ v) ∧
    (inZBand u v 1 m ↔ u ≤ m ∧ m ≤ v - 1) := by
  simp at h
  unfold inZBand
  omega

theorem live_no_quarter_tie (i : Nat) (hi : 1 ≤ i) (j P a : Int)
    (hp : P ∈ [scale i, scale i / 4]) :
    let k := 4 * j + 2
    4 * mag (k - a * P) ≠ P ∧ 4 * mag (k - a * P - P / 2) ≠ P := by
  have divisor : 16 ∣ P := by
    cases i with
    | zero => omega
    | succ i =>
      have := (scale_mod i).1
      simp [scale_step] at hp
      omega
  obtain ⟨b, hb⟩ := divisor
  have ha : a * P = 16 * (a * b) := by rw [hb]; grind
  unfold mag
  omega

-- Compare with the even centers on either side of the Euclidean remainder.
theorem odd_filter_iff (i : Nat) (j : Int) :
    let D := scale i
    let k := 4 * j + 2
    (∀ a : Int, D / 2 < mag (k - a * (2 * D))) ↔
      ∃ s : Int, inBlock i (2 * s + 1) k := by
  let D := scale i
  let k := 4 * j + 2
  have hd : 16 ≤ D := (scale_mod i).2.2
  have center (s : Int) : (2 * s + 1) * D = s * (2 * D) + D := by grind
  change (∀ a : Int, D / 2 < mag (k - a * (2 * D))) ↔
    ∃ s : Int, mag (k - (2 * s + 1) * D) < D / 2
  have even : 16 ∣ D := (scale_mod i).1
  simp only [center, mag]
  constructor
  · intro h
    let s := k / (2 * D)
    refine ⟨s, ?_⟩
    have left := h s
    have right := h (s + 1)
    rw [Int.add_mul, Int.one_mul] at right
    have div : s * (2 * D) + k % (2 * D) = k := Int.ediv_mul_add_emod _ _
    have lo := Int.emod_nonneg k (show 2 * D ≠ 0 by omega)
    have hi := Int.emod_lt_of_pos k (show 0 < 2 * D by omega)
    omega
  · rintro ⟨s, hs⟩ a
    rcases (show a ≤ s ∨ s < a by omega) with h | h
    · have := Int.mul_le_mul_of_nonneg_right h (show 0 ≤ 2 * D by omega)
      omega
    · have := spaced (show 0 ≤ 2 * D by omega) h
      omega

theorem shift_center (i : Nat) (a c : Int) :
    (8 * a + c) * scale i = a * scale (i + 1) + c * scale i := by
  rw [scale_step]
  grind

theorem nested (i : Nat) (a c k : Int) (hc : c ∈ [-3, -1, 1, 3])
    (h : inBlock i (8 * a + c) k) : inBlock (i + 1) a k := by
  have hd := (scale_mod i).2.2
  have step := scale_step i
  unfold inBlock mag at h ⊢
  rw [shift_center] at h
  simp at hc
  rcases hc with rfl | rfl | rfl | rfl <;> omega

theorem odd_child_unique_parent (i : Nat) (s k : Int)
    (h : inBlock i (2 * s + 1) k) :
    let a := (2 * s + 1 + 4) / 8
    2 * s + 1 - 8 * a ∈ [-3, -1, 1, 3] ∧ inBlock (i + 1) a k ∧
    ∀ a' : Int, a' ≠ a → ¬ inBlock (i + 1) a' k := by
  let a := (2 * s + 1 + 4) / 8
  let c := 2 * s + 1 - 8 * a
  have hc : c ∈ [-3, -1, 1, 3] := by simp [c, a]; omega
  have ha := nested i a c k hc (by rw [show 8 * a + c = 2 * s + 1 by omega]; exact h)
  exact ⟨hc, ha, fun _ ne h' => ne (same_block h' ha)⟩

theorem even_child_straddles_boundary (i : Nat) (a : Int) :
    let k := 8 * a * scale i + 4 * scale i
    inBlock i (8 * a + 4) k ∧ ¬ inBlock (i + 1) a k ∧
      ¬ inBlock (i + 1) (a + 1) k := by
  have hd := (scale_mod i).2.2
  have gap := block_gap (i + 1) a
  have eq : a * scale (i + 1) + scale (i + 1) / 2 =
      8 * a * scale i + 4 * scale i := by
    rw [scale_step, show a * (8 * scale i) = 8 * a * scale i by grind]
    omega
  rw [eq] at gap
  refine ⟨?_, gap.1, gap.2.1⟩
  unfold inBlock mag
  rw [Int.add_mul]
  omega

theorem branch_bit_const_on_odd_child (i : Nat) (a c : Int)
    (hc : c ∈ [-3, -1, 1, 3]) :
    ∀ k : Int, inBlock i (8 * a + c) k → (branchOne i k ↔ c = -1 ∨ c = 1) := by
  intro k h
  have parent := nested i a c k hc h
  have hd := (scale_mod i).2.2
  have step := scale_step i
  unfold inBlock mag at h
  rw [shift_center] at h
  constructor
  · rintro ⟨b, hb⟩
    unfold mag at hb
    have near : inBlock (i + 1) b k := by unfold inBlock mag; omega
    have eq := same_block near parent
    subst b
    simp at hc
    rcases hc with rfl | rfl | rfl | rfl <;> omega
  · intro inner
    refine ⟨a, ?_⟩
    unfold mag
    rcases inner with rfl | rfl <;> omega

theorem root_half_has_both_branches (i : Nat) :
    (∀ k, inBlock i 1 k → 0 ≤ k ∧ k < 4 * scale i ∧ branchOne i k) ∧
    (∀ k, inBlock i 3 k → 0 ≤ k ∧ k < 4 * scale i ∧ ¬ branchOne i k) ∧
    (inBlock i 1 (scale i + 2) ∧ ∃ j : Int, scale i + 2 = 4 * j + 2) ∧
    (inBlock i 3 (3 * scale i + 2) ∧ ∃ j : Int, 3 * scale i + 2 = 4 * j + 2) := by
  have ⟨div, _, hd⟩ := scale_mod i
  have inner := branch_bit_const_on_odd_child i 0 1 (by decide)
  have outer := branch_bit_const_on_odd_child i 0 3 (by decide)
  refine ⟨?_, ?_, ⟨?_, scale i / 4, by omega⟩, ⟨?_, 3 * scale i / 4, by omega⟩⟩
  · intro k h
    have bit := (inner k h).mpr (Or.inr rfl)
    unfold inBlock mag at h
    exact ⟨by omega, by omega, bit⟩
  · intro k h
    have bit : ¬ branchOne i k := by rw [outer k h]; decide
    unfold inBlock mag at h
    exact ⟨by omega, by omega, bit⟩
  · unfold inBlock mag
    omega
  · unfold inBlock mag
    omega

end Pillar
