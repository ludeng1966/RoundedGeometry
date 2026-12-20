import MatrixRows

namespace Wiring
open Pillar
variable {f : Formula} {j i : Nat} {a b k l z w r s : Int}

def Anchor (f : Formula) (k : Int) := scale f.n/2 ≤ k ∧ k < 3*scale f.n/2
def Live (k : Int) := k%4 = 2
def phase (k : Int) := (k-2)/4

def idx (j : Nat) (k : Int) := (k+scale j/2)/scale j
def Supported (j : Nat) (k : Int) := inBlock j (idx j k) k
def center (j : Nat) (a : Int) := a*scale j+2

theorem idx_bounds (j : Nat) (k : Int) :
    idx j k * scale j - scale j/2 ≤ k ∧ k < idx j k * scale j + scale j/2 := by
  have v := scale_mod j
  have e := Int.ediv_mul_add_emod (k+scale j/2) (scale j)
  have m := Int.emod_nonneg (k+scale j/2) (show scale j ≠ 0 by omega)
  have n := Int.emod_lt_of_pos (k+scale j/2) (show 0 < scale j by omega)
  unfold idx
  omega

theorem idx_unique (h : inBlock j a k) : idx j k = a := by
  have v := scale_mod j
  have m := idx_bounds j k
  unfold inBlock mag at h
  rcases (show idx j k < a ∨ idx j k = a ∨ a < idx j k by omega) with e|e|e
  · have := spaced (d:=scale j) (by omega) e; omega
  · exact e
  have := spaced (d:=scale j) (by omega) e; omega

theorem block_supported (h : inBlock j a k) : Supported j k := by
  unfold Supported; rwa [idx_unique h]

theorem in_next_blocks (u : inBlock j a k) (v : inBlock j b l) (h : Next k l) : a = b := by
  have d := scale_mod j
  unfold Next at h
  unfold inBlock mag at u v
  rcases (show a < b ∨ a = b ∨ b < a by omega) with e|e|e
  · have := spaced (d:=scale j) (by omega) e; omega
  · exact e
  have := spaced (d:=scale j) (by omega) e; omega

theorem center_live (j : Nat) (a : Int) : Live (center j a) ∧ inBlock j a (center j a) := by
  have := scale_mod j
  obtain ⟨u,hu⟩ := (scale_mod j).1
  have e : a*scale j = 16*(a*u) := by rw [hu]; grind
  unfold Live center inBlock mag
  omega

theorem Live.form (v : Live k) : k = 4*phase k+2 := by unfold Live phase at *; omega

theorem Live.next (u : Live k) (v : Live l) (h : Next k l) : k = l := by
  unfold Live Next at *; omega

theorem Live.support (v : Live k) (j : Nat) : Supported j k := by
  have m := idx_bounds j k
  have d := scale_mod j
  obtain ⟨u,hu⟩ := d.1
  have : idx j k * scale j = 16*(idx j k * u) := by rw [hu]; grind
  unfold Live at v
  unfold Supported inBlock mag
  omega

theorem root_block (f : Formula) (k : Int) :
    inBlock f.n 1 k ↔ scale f.n/2 < k ∧ k < 3*scale f.n/2 := by
  have := scale_mod f.n
  unfold inBlock mag
  rw [Int.one_mul]
  omega

theorem root_index (a : Anchor f k) : idx f.n k = 1 := by
  have h := idx_bounds f.n k
  have d := scale_mod f.n
  unfold Anchor at a
  rcases (show idx f.n k < 1 ∨ idx f.n k = 1 ∨ 1 < idx f.n k by omega) with m|m|m
  · have l := spaced (d:=scale f.n) (by omega) m
    rw [Int.one_mul] at l; omega
  · exact m
  have l := spaced (d:=scale f.n) (by omega) m
  rw [Int.one_mul] at l; omega

theorem block_between (u : inBlock j a k) (v : inBlock j a l) (m : k ≤ z) (n : z ≤ l) :
    inBlock j a z := by unfold inBlock mag at *; omega

theorem anchor_between (u : Anchor f k) (v : Anchor f l) (m : k ≤ z) (n : z ≤ l) :
    Anchor f z := by unfold Anchor at *; omega

/-- Exact vertical input ranks. The formula covers the phase wrap, without
an artificial edge between nonconsecutive live slices. -/
def Band (lo hi k z : Int) := 4*lo-1 < 4*z+k-2 ∧ 4*z+k-2 < 4*hi+1

theorem live_band (v : Live k) : Band r s k z ↔ r ≤ z+phase k ∧ z+phase k ≤ s := by
  have := v.form
  unfold Band; omega

theorem lift_band (h : Next k l) (v : Live k) (b : Band r s l z) : Band r s k z := by
  have := v.form
  unfold Band Next at *; omega

theorem band_between (u : Band r s k a) (v : Band r s k b) (l : a ≤ z) (h : z ≤ b) :
    Band r s k z := by unfold Band at *; omega

theorem band_bridge (k l : Int) (near : Next k l) (thick : r+8 ≤ s) :
    Band r s k (r+2-phase k) ∧ Band r s l (r+2-phase k) := by
  unfold Next Band phase at *
  omega

theorem band_meeting {r' s' : Int} (a : Band r s k z) (b : Band r' s' l w)
    (m : Next k l) (n : Next z w) : r ≤ s'+1 ∧ r' ≤ s+1 := by
  unfold Next Band at *; omega

end Wiring
