import PhasePartClock

/-! The signed block and the spacing exponent use one division.
Out-of-range collar offsets are intercepted before a block lookup. -/
open Unified
namespace Wiring.Phase.Guards.Front.Cost
open Unified.Rails.Endpoint Unified.Rails.Endpoint.Upper
open Wiring.Phase.Slices
variable {I : Instance} {s : Bits.Stream} {n : Nat} {σ : Bool} {F : Rank.Format}
variable {w : Nat} {r x y : Int} {c : Rule} {j k : Nat}
open Serial

def Room (n w : Nat) := 32*n+64 ≤ w

theorem room (n : Nat) : Room n (width n) := by unfold Room width;omega
theorem Room.large (a : Room n w) : Large n w := by unfold Room at a;unfold Large;omega

theorem Room.run (a : Room n w) : runMax n < 2^w :=
  Serial.fits (run_bits n) (by unfold Room at a;omega)

def blockCells (w : Nat) (F : Rank.Format) (i : Int) :=
  let d := divide w (Rank.B F) w i.natAbs
  let u := plus w d.1.1 0 1
  let l := Serial.cut w d.1.1 1
  let b := if sign i then -(u.1:Int) else (d.1.1:Int)
  ((b,l.1),d.2+u.2+l.2+1)

def blockMax (w : Nat) := quantum w+2*w+4

theorem block_cells (p : formatCharge F ≤ n) (l : Room n w) (a : r.natAbs ≤ Rank.K F+1) :
    (blockCells w F r).1 = (band F r,level F r) ∧
      (blockCells w F r).2 ≤ blockMax w := by
  obtain ⟨d,b,_⟩ := block_width p l.large
  have e := rank_limit p
  have k := small w
  unfold Room at l
  have h : r.natAbs < 2^w := Serial.fits (by omega : r.natAbs ≤ 2^n) (by omega)
  have u := Nat.lt_of_le_of_lt (Nat.div_le_self r.natAbs (Rank.B F)) h
  have g := (costs h b).2.2.2 d
  rw [divide_ok h d b] at g
  have z := plus_ok u (show 0<2^w by omega) (Nat.le_refl 1)
  simp only [blockCells,divide_ok h d b,cut_ok u (show 1<2^w by omega),z,Nat.add_zero,
    sign,decide_eq_true_eq,band,level,blockMax]
  dsimp only at g
  split <;> simp only [Prod.mk.injEq] <;> constructor
  all_goals first | omega | exact ⟨by omega,trivial⟩ | trivial

def shadeCells (w : Nat) (F : Rank.Format) (A : Axis) (r i : Int) :=
  let z := add w r i
  let a := before w z.1 A.a
  let b := before w A.b z.1
  let m := if a.1 then A.a else if b.1 then A.b else z.1
  let u := blockCells w F m
  let y := add w u.1.1 (if a.1 then -1 else if b.1 then 1 else 0)
  (y.1,z.2+a.2+b.2+u.2+y.2+3)

def shadeMax (w : Nat) := blockMax w+6*w+13

theorem shade_cells (p : formatCharge F ≤ n) (l : Room n w) (m : LegalRule F c)
    (a : r.natAbs ≤ Rank.K F+1) (u : x.natAbs ≤ 3) :
    (shadeCells w F c.axis r x).1 = shade F c.axis (r+x) ∧
    (shadeCells w F c.axis r x).1.natAbs ≤ n+4 ∧
    (shadeCells w F c.axis r x).2 ≤ shadeMax w := by
  have e := rank_limit p
  have g := small w
  have t := c.axis.valid
  unfold LegalRule Unified.limit at m
  have wide := l
  unfold Room at l
  have b : c.axis.a.natAbs < 2^w := Serial.fits (n:=n) (by omega) (by omega)
  have d : c.axis.b.natAbs < 2^w := Serial.fits (n:=n) (by omega) (by omega)
  have z := add_ok (x:=r) (y:=x) (Serial.fits (n:=n) (by omega) (by omega : n<w)) (by omega)
  have y : (r+x).natAbs < 2^w :=
    Serial.fits (n:=n+2) (by rw [Nat.pow_succ,Nat.pow_succ];have := small n;omega) (by omega)
  have i := before_ok y b
  have j := before_ok d y
  let v := if r+x<c.axis.a then c.axis.a else if c.axis.b<r+x then c.axis.b else r+x
  let off : Int := if r+x<c.axis.a then -1 else if c.axis.b<r+x then 1 else 0
  have k : v.natAbs ≤ Rank.K F+1 := by unfold v;repeat' first | omega | split
  have h := block_cells p wide k
  have s := small_bands p k
  have o : off.natAbs ≤ 1 := by unfold off;repeat' first | omega | split
  have q := add_ok (x:=band F v) (y:=off) (w:=w) (by omega) (by omega)
  simp only [shadeCells,z.1,i.1,j.1,decide_eq_true_eq,shadeMax]
  change (add w (blockCells w F v).1.1 off).1 = _ ∧ (add w (blockCells w F v).1.1 off).1.natAbs ≤ _ ∧ _
  have eq : band F v+off=shade F c.axis (r+x) := by unfold v off shade;repeat' first | omega | split
  dsimp only [v,off] at h q s o eq ⊢
  simp only [h.1,q.1]
  exact ⟨eq,by omega,by omega⟩

end Wiring.Phase.Guards.Front.Cost
