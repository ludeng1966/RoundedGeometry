import RN32Proof.MixedBounds

open Lean.Grind Std
namespace RN.Mixed
set_option exponentiation.threshold 2048
set_option maxRecDepth 8192

/-- Exact decimal inputs are rounded once to the specified formats. -/
def extension := single.rn (1/10)
def tau := double.rn (1/20000)
def edge (y : Rat) := single.rn (single.rn y + extension)
def base (y : Rat) := double.rn (y + extension)
def probe (y δ : Rat) := single.rn (double.rn (base y + δ))
def budget : Rat := 1/131072 + 2*(1/65536) + 1/17592186044416

theorem extension_exact : extension = 13421773/134217728 := by
  have idx := single.index_of_walls (i:=0x3dcccccd) (x:=1/10)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  unfold extension Format.rn
  rw [idx]
  decide +kernel

theorem tau_exact : tau = 7378697629483821/147573952589676412928 := by
  have idx := double.index_of_walls (i:=0x3f0a36e2eb1c432d) (x:=1/20000)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  unfold tau Format.rn
  rw [idx]
  decide +kernel

theorem budget_strict :
    budget = 1/(2:Rat)^17 + 2*(1/(2:Rat)^16) + 1/(2:Rat)^44 ∧ budget < tau := by
  rw [tau_exact]
  decide +kernel

/-- The intermediate ranges and rounding errors are derived, not supplied.
This stronger bound works for any rational input between zero and 256,
including every binary64 input in the paper's half-open page. -/
theorem edge_error {y : Rat} (lo : 0 ≤ y) (hi : y ≤ 256) :
    y+extension-(1/131072+1/65536) ≤ edge y ∧
    edge y ≤ y+extension+(1/131072+1/65536) := by
  have E : 0 < extension ∧ extension < 1 := by rw [extension_exact]; decide +kernel
  have a := single_256 (x:=y) (by grind) hi
  have b := single_512 (x:=single.rn y + extension) (by grind) (by grind)
  unfold edge
  grind

theorem probe_error {y δ : Rat} (lo : 0 ≤ y) (hi : y ≤ 256) (l : -1 ≤ δ) (h : δ ≤ 1) :
    y+extension+δ-(1/65536+1/17592186044416) ≤ probe y δ ∧
    probe y δ ≤ y+extension+δ+(1/65536+1/17592186044416) := by
  have E : 0 < extension ∧ extension < 1 := by rw [extension_exact]; decide +kernel
  have a := double_512 (x:=y+extension) (by grind) (by grind)
  have b := double_512 (x:=double.rn (y+extension)+δ) (by grind) (by grind)
  have c := single_512 (x:=double.rn (double.rn (y+extension)+δ)) (by grind) (by grind)
  unfold probe base
  grind

theorem mixed_error {y δ : Rat} (lo : 0 ≤ y) (hi : y ≤ 256) (l : -1 ≤ δ) (h : δ ≤ 1) :
    -budget ≤ probe y δ-edge y-δ ∧ probe y δ-edge y-δ ≤ budget := by
  have := edge_error lo hi
  have := probe_error lo hi l h
  unfold budget
  grind

/-- Both signed bounds and the strict ordering needed for the inclusive
right-edge test. This says nothing about retained proxies or other code. -/
theorem box256 {y : Rat} (lo : 0 ≤ y) (hi : y < 256) :
    (-budget ≤ probe y tau-edge y-tau ∧ probe y tau-edge y-tau ≤ budget) ∧
    (-budget ≤ probe y (-tau)-edge y+tau ∧ probe y (-tau)-edge y+tau ≤ budget) ∧
    budget < tau ∧ probe y (-tau) < edge y ∧ edge y < probe y tau := by
  have small : 0 < tau ∧ tau < 1 := by rw [tau_exact]; decide +kernel
  have p := mixed_error (δ:=tau) lo (by grind) (by grind) (by grind)
  have m := mixed_error (δ:= -tau) lo (by grind) (by grind) (by grind)
  have := budget_strict.2
  grind

end RN.Mixed
