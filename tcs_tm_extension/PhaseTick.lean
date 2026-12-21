import PhaseQuick
import SerialBlocks

/-! A bit-serial implementation of a rank value. The quotient and
remainder are produced together. The register is sign-magnitude and
the final factor of two simply appends a low zero. -/
open Unified
namespace Wiring.Phase.Guards.Front.Cost
open Unified.Rails.Endpoint Unified.Rails.Endpoint.Upper
open Wiring.Phase.Slices
variable {I : Instance} {s : Bits.Stream} {n : Nat} {σ : Bool} {F : Rank.Format}
variable {w : Nat} {r x y : Int} {c : Rule} {j k : Nat}
open Serial

def width (n : Nat) := 128*(n+1)
def Large (n w : Nat) := 4*n+12 ≤ w

theorem wide (n : Nat) : Large n (width n) := by unfold Large width; omega

theorem block_width (p : formatCharge F ≤ n) (l : Large n w) :
    0 < Rank.B F ∧ Rank.B F < 2^w ∧ Rank.B F ≤ 2^n := by
  have b : Rank.B F ≤ 2^n :=
    Nat.pow_le_pow_right (by decide) (by unfold formatCharge at p; omega)
  exact ⟨Nat.pow_pos (by decide),fits b (by unfold Large at l; omega),b⟩

def tickCells (w : Nat) (F : Rank.Format) (r : Int) : Int × Nat :=
  let b := Rank.B F
  let d := divide w b w r.natAbs
  let e := Serial.cut w d.1.1 1
  let t := minus w r.natAbs b 0
  let f := plus w d.1.2 (if t.1.2=0 then b else 0) 0
  let a := Serial.shift f.1 e.1
  (signed (sign r) (2*a.1),d.2+e.2+t.2+f.2+a.2+1)

def tickMax (w : Nat) := quantum w + 4*w+10

theorem tick_cells (p : formatCharge F ≤ n) (l : Large n w) (a : r.natAbs ≤ Rank.K F+1) :
    (tickCells w F r).1 = tick F r ∧ (tickCells w F r).2 ≤ tickMax w := by
  obtain ⟨d,b,_⟩ := block_width p l
  have rnk := rank_limit p
  have bs := block_limit p a
  unfold Large at l
  have h : r.natAbs < 2^w := fits (by omega : r.natAbs ≤ 2^n) (by omega)
  have u := Nat.lt_of_le_of_lt (Nat.div_le_self r.natAbs (Rank.B F)) h
  have v := Nat.lt_trans (Nat.mod_lt r.natAbs d) b
  have o : 1 < 2^w := by have := small w; omega
  have e := borrow h b
  have z : (if (minus w r.natAbs (Rank.B F) 0).1.2=0 then Rank.B F else 0) =
      (if r.natAbs < Rank.B F then 0 else Rank.B F) := by
    simp only [e.1]; split <;> split <;> omega
  have g := (costs h b).2.2.2 d
  rw [divide_ok h d b] at g
  simp only [tickCells,divide_ok h d b,cut_ok u o,e.2.2,z,
    plus_ok v (show (if r.natAbs < Rank.B F then 0 else Rank.B F) < 2^w by split <;> omega)
      (Nat.zero_le 1),Nat.add_zero,shift_ok]
  refine ⟨?_,by unfold tickMax; dsimp only at g; omega⟩
  simp only [tick,fast,Rank.sig,signed,sign,decide_eq_true_eq,Int.natAbs_natCast,
    Int.natCast_mul,Int.natCast_pow,show ((2:Nat):Int)=2 by rfl]
  split <;> omega

def halfCell (x : Int) := signed (sign x) (x.natAbs/2)

theorem half_fast (F : Rank.Format) (r : Int) :
    halfCell (tick F r) = fast F r := by
  have h (x : Int) : halfCell (2*x)=x := by
    by_cases e : 2*x < 0 <;> simp [halfCell,signed,sign,e] <;> omega
  exact h _

def thresholdCells (w : Nat) (F : Rank.Format) (i : Int) :=
  let r := add w i 1
  let a := tickCells w F i
  let b := tickCells w F r.1
  let j := add w (halfCell a.1) (halfCell b.1)
  let z := add w j.1 (if evenFlag i then 1 else 0)
  (z.1,a.2+b.2+j.2+r.2+z.2+3)

def thresholdCellMax (w : Nat) := 2*tickMax w+6*w+12

theorem threshold_cells (p : formatCharge F ≤ n) (l : Large n w) (m : LegalRule F c) :
    (thresholdCells w F c.w).1 = threshold F c.w ∧
      (thresholdCells w F c.w).2 ≤ thresholdCellMax w := by
  have e := rank_limit p
  unfold LegalRule Unified.limit at m
  have a : c.w.natAbs ≤ Rank.K F+1 := by omega
  have b : (c.w+1).natAbs ≤ Rank.K F+1 := by omega
  have x := tick_cells p l a
  have y := tick_cells p l b
  have u := (tick_width p a).1
  have v := (tick_width p b).1
  unfold Large at l
  have z0 : 1 < 2^w := by have := small w; omega
  have d := add_ok (x:=c.w) (fits (by omega : c.w.natAbs ≤ 2^n) (by omega : n<w))
    (y:=1) z0
  have f := add_ok (fits u (by omega : n<w)) (fits v (by omega))
  have g : (fast F c.w+fast F (c.w+1)).natAbs ≤ 2^(n+1) := by rw [Nat.pow_succ]; omega
  have h := add_ok (fits g (by omega : n+1<w)) (y:=if c.w%2=0 then 1 else 0) (by split <;> omega)
  simp only [thresholdCells,thresholdCellMax,d.1,x.1,y.1,half_fast,f.1,low_bit,
    decide_eq_true_eq,h.1,threshold]
  exact ⟨trivial,by omega⟩

end Wiring.Phase.Guards.Front.Cost
