import PhaseScoreData

/-! The actual score computation used by the first partition.
Its range proof is independent of score correctness and uses
monotonicity and the parsed guard budget. -/
open Unified
namespace Wiring.Phase.Guards.Front.Cost
open Unified.Rails.Endpoint Unified.Rails.Endpoint.Upper
open Wiring.Phase.Slices
variable {I : Instance} {s : Bits.Stream} {n : Nat} {σ : Bool} {F : Rank.Format}
variable {w : Nat} {r x y : Int} {c : Rule} {j k : Nat}
open Serial

def atBlock (w : Nat) (g : Input) (j : Nat) :=
  let i := add w g.origin j
  let b := blockCells w g.fmt i.1
  (b.1,i.2+b.2+1)

def atMax (w : Nat) := blockMax w + 2*w+4

theorem y_bits (h : readBits3 s = some I) (ok : I.Legal) (l : Room s.length w) :
    H I+1 < 2^w := by
  have := (y_bound h ok).1
  exact Serial.fits (n:=s.length+1) (by omega) (by unfold Room at l;omega)

theorem at_block (h : readBits3 s = some I) (ok : I.Legal) (l : Room s.length w) (u : j≤H I) :
    let g := extract I
    (atBlock w g j).1 = (g.block j,level g.fmt (g.anchor j)) ∧
    (atBlock w g j).2 ≤ atMax w ∧ (g.block j).natAbs ≤ s.length+3 ∧
    level g.fmt (g.anchor j) ≤ s.length+1 := by
  have p : formatCharge (fmt I) ≤ s.length := read_charge h 0
  have r := rank_limit p
  have i := anchor_width ok (j:=j) (Nat.le_trans u (Nat.le_max_right ..))
  have e := anchor_width ok (j:=0) (Nat.zero_le _)
  have x := block_cells p l i
  have y := small_bands p i
  have z := block_limit p i
  have q := y_bits h ok l
  have d : (extract I).origin.natAbs ≤ Rank.K (fmt I)+1 := by
    simpa only [kRank,Input.anchor,Int.natCast_zero,Int.add_zero] using e
  have a := add_ok (x:=(extract I).origin) (y:=j)
    (Serial.fits (n:=s.length) (by omega) (by unfold Room at l;omega : s.length<w)) (by omega)
  simp only [atBlock,a.1,atMax]
  refine ⟨x.1,Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add a.2 x.2) _) (by omega),y,?_⟩
  change (kRank I j).natAbs / Rank.B (fmt I)-1 ≤ s.length+1
  omega

def drift (w : Nat) (g : Input) (j : Nat) :=
  let t := atBlock w g j
  let u := atBlock w g 0
  let z := add w t.1.1 (-u.1.1)
  (z.1.toNat,t.2+u.2+z.2+1)

def driftMax (w : Nat) := 2*atMax w + 2*w + 4

theorem drift_ok (h : readBits3 s = some I) (ok : I.Legal) (l : Room s.length w) (u : j≤H I) :
    let g := extract I
    (drift w g j).1 = (g.block j-g.block 0).toNat ∧ (drift w g j).2 ≤ driftMax w := by
  have t := at_block h ok l u
  have f := at_block h ok l (j:=0) (Nat.zero_le _)
  have := small w
  unfold Room at l
  have a := add_ok (x:=(extract I).block j) (y:=-((extract I).block 0)) (w:=w)
    (by omega) (by rw [Int.natAbs_neg];omega)
  simp only [drift,t.1,f.1,a.1,driftMax]
  exact ⟨rfl,by omega⟩

def scoreCells (w : Nat) (g : Input) (j : Nat) :=
  let a := drift w g j
  let b := natSum w (deltaCells w g j) g.rules
  let c := natSum w (markCells w j) g.marks
  let x := plus w a.1 b.1 0
  let z := plus w x.1 c.1 0
  (z.1,a.2+b.2+c.2+x.2+z.2+1)

def scoreMax (n w : Nat) := driftMax w + (1+4*n*(deltaMax n w+w+2)) +
  (1+6*(2*w+4+w+2)) + 2*w+3

theorem score_clock (h : readBits3 s = some I) (ok : I.Legal) (l : Room s.length w) :
    Labelled w (scoreMax s.length w) 0 (H I) (scoreCells w (extract I)) (extract I).score := by
  intro j _ u
  rw [Nat.zero_add] at u
  let g := extract I
  have m := (g.order u).1
  have b := g.score_bound (H I)
  have r : g.runBound (H I) ≤ runMax s.length := by unfold g;rw [(size ok).2];exact cap_le h ok
  have t := Nat.lt_of_le_of_lt m (Nat.lt_trans b (Nat.lt_of_le_of_lt r l.run))
  have v := y_bits h ok l
  have d := drift_ok h ok l u
  unfold Input.score at t
  have x := nat_sum (delta_cells h ok l u)
    (show Input.sum g.rules (g.change j)<2^w by omega)
  have y := nat_sum (T:=g.marks) (f:=markCells w j) (g:=Input.pin j) (fun i k => mark_cells (show j<2^w by omega)
    (Nat.lt_of_le_of_lt (mark_bound ok k) v))
    (show Input.sum g.marks (Input.pin j)<2^w by omega)
  have e := plus_ok (show (g.block j-g.block 0).toNat<2^w by omega)
    (show Input.sum g.rules (g.change j)<2^w by omega) (Nat.zero_le 1)
  have i := plus_ok (show (g.block j-g.block 0).toNat+Input.sum g.rules (g.change j)<2^w by omega)
    (show Input.sum g.marks (Input.pin j)<2^w by omega) (Nat.zero_le 1)
  have z : g.rules.length ≤ 4*s.length := by rw [show g.rules.length=_ from (size ok).1];have := rows_le h;omega
  have f := Nat.mul_le_mul_right (deltaMax s.length w+w+2) z
  have a : g.marks.length = 6 := rfl
  rw [a] at y
  unfold g at *
  simp only [scoreCells,d.1,x.1,y.1,e,Nat.add_zero,i,scoreMax]
  exact ⟨rfl,t,by omega⟩

end Wiring.Phase.Guards.Front.Cost
