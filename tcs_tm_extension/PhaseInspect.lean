import PhaseTick

/-! Arithmetic for a single comparison along a guard cut. The anchor
and target rank are both generated at the queried indices. -/
open Unified
namespace Wiring.Phase.Guards.Front.Cost
open Unified.Rails.Endpoint Unified.Rails.Endpoint.Upper
open Wiring.Phase.Slices
variable {I : Instance} {s : Bits.Stream} {n : Nat} {σ : Bool} {F : Rank.Format}
variable {w : Nat} {r x y : Int} {c : Rule} {j k : Nat}
open Serial

def positionCells (w : Nat) (F : Rank.Format) (a : Int) (k : Nat) :=
  let z := add w a k
  let t := tickCells w F z.1
  (t.1,z.2+t.2+1)

def posMax (w : Nat) := tickMax w + 2*w + 4

theorem position_cells (p : formatCharge F ≤ n) (l : Large n w)
    (a : r.natAbs ≤ Rank.K F+1) (b : (r+k).natAbs ≤ Rank.K F+1) :
    (positionCells w F r k).1 = tick F (r+k) ∧
      (positionCells w F r k).2 ≤ posMax w := by
  have z := tick_cells p l b
  have e := rank_limit p
  unfold Large at l
  have m : (k:Int).natAbs ≤ 2^(n+1) := by rw [Nat.pow_succ]; omega
  have u := add_ok (x:=r) (fits (n:=n) (by omega) (by omega : n<w)) (fits m (by omega))
  simp only [positionCells,u.1,z.1,posMax]
  exact ⟨trivial,by omega⟩

def inspectCells (w : Nat) (F : Rank.Format) (a : Int) (j : Nat) (c : Rule) (k : Nat) :=
  let y := positionCells w F a j
  let x := positionCells w F c.axis.a k
  let h := thresholdCells w F c.w
  let t := add w y.1 x.1
  let r := before w t.1 h.1
  (r.1,y.2+x.2+h.2+t.2+r.2+1)

def inspectMax (w : Nat) := 2*posMax w + thresholdCellMax w + 3*w+6

theorem inspect_cells (p : formatCharge F ≤ n) (l : Large n w)
    (a : r.natAbs ≤ Rank.K F+1) (b : (r+j).natAbs ≤ Rank.K F+1)
    (m : LegalRule F c) (u : k < c.axis.len) :
    (inspectCells w F r j c k).1 = inspect F c (tick F (r+j)) k ∧
      (inspectCells w F r j c k).2 ≤ inspectMax w := by
  have z := threshold_cells p l m
  have q := threshold_width p m
  unfold LegalRule Unified.limit at m
  unfold Axis.len at u
  have v : c.axis.a.natAbs ≤ Rank.K F+1 := by omega
  have t : (c.axis.a+k).natAbs ≤ Rank.K F+1 := by omega
  have g := position_cells p l a b
  have f := position_cells p l v t
  have aa := (tick_width p b).2.1
  have bb := (tick_width p t).2.1
  have h : (tick F (r+j)+tick F (c.axis.a+k)).natAbs ≤ 2^(n+2) := by rw [Nat.pow_succ];omega
  unfold Large at l
  have s := add_ok (fits aa (by omega : n+1<w)) (fits bb (by omega))
  have i := before_ok (fits h (by omega : n+2<w)) (fits q (by omega))
  simp only [inspectCells,g.1,f.1,z.1,s.1,i.1,inspect,inspectMax]
  exact ⟨trivial,by omega⟩

end Wiring.Phase.Guards.Front.Cost
