import PhaseIncident

/-! Four serial lower-bound searches produce the target rectangle
of one guard on one slice. A row is charged even when deactivated,
including the dead flank on the virtual seam. -/
open Lean.Grind Std RN open Unified
namespace Wiring.Phase.Guards.Front.Cost
open Unified.Rails.Endpoint Unified.Rails.Endpoint.Upper
open Wiring.Phase.Slices
variable {I : Instance} {s : Bits.Stream} {n : Nat} {σ : Bool} {F : Rank.Format}
variable {w j : Nat} {b : Bool} {a : Tag I}
open Wiring.Frame

def timedSeg (w : Nat) (ok : I.Legal) (a : Tag I) (z : Bool) :=
  let u := (false,a.2)
  let p := rankCells w (extract I) (lowKey ok z u).1.val a.1
  let q := rankCells w (extract I) (highKey ok z u).1.val a.1
  ((⟨p.1,q.1⟩ : Seg), p.2 + q.2)

def timedBox (w : Nat) (ok : I.Legal) (a : Tag I) :=
  let y := Serial.add w (box I 0).a a.1
  let x := timedSeg w ok a false
  let z := timedSeg w ok a true
  (triple (⟨y.1,y.1⟩ : Seg) x.1 z.1,y.2+x.2+z.2)

def oneRank (n w : Nat) := rankPrice w + (n+1)*locatePrice w
def boxMax (n w : Nat) := 2*w+3+4*oneRank n w

theorem one_rank (h : readBits3 s = some I) (ok : I.Legal) (l : Large s.length w)
    (c : {r // r ∈ (extract I).rules}) (u : j ≤ lengthY I) :
    (rankCells w (extract I) c.val j).1 = (extract I).pos c.val j ∧
    (rankCells w (extract I) c.val j).2 ≤ oneRank s.length w := by
  obtain ⟨e,t⟩ := rank_cells h ok l c.property u
  have p := (locate_width (read_charge h 0) (rule_ok ok c.property) ((extract I).Y j)).2.1
  exact ⟨e,Nat.le_trans t (Nat.add_le_add_left (Nat.mul_le_mul_right _ p) _)⟩

theorem timed_seg (h : readBits3 s = some I) (ok : I.Legal) (l : Large s.length w)
    (u : a.1 ≤ lengthY I) (z : Bool) :
    (timedSeg w ok a z).1 = brick I a (axisNo z) ∧
    (timedSeg w ok a z).2 ≤ 2*oneRank s.length w := by
  have p := one_rank h ok l (lowKey ok z (false,a.2)).1 u
  have q := one_rank h ok l (highKey ok z (false,a.2)).1 u
  simp only [timedSeg,p.1,q.1]
  exact ⟨by cases z <;> rfl,by omega⟩

theorem timed_box (h : readBits3 s = some I) (ok : I.Legal) (l : Large s.length w)
    (u : a.1 ≤ lengthY I) :
    (timedBox w ok a).1 = brick I a ∧ (timedBox w ok a).2 ≤ boxMax s.length w := by
  have f := timed_seg h ok l u false
  have g := timed_seg h ok l u true
  have b := bounds ok 0
  have e := (box I 0).valid
  have r : Rank.K (fmt I) < 2^s.length := rank_limit (read_charge h 0)
  have i := (y_bound h ok).2
  unfold Large at l
  have p := Serial.add_ok (x:=(box I 0).a) (y:=a.1)
    (Serial.fits (n:=s.length) (by omega) (by omega : s.length<w))
    (Serial.fits (n:=s.length+1) (by omega) (by omega))
  simp only [timedBox,p.1,f.1,g.1,boxMax]
  exact ⟨rfl,by omega⟩

def rowWork (w : Nat) (ok : I.Legal) (j : Nat) :=
  Input.sum (rowList I) fun r => (timedBox w ok (j,r)).2

theorem row_bound (h : readBits3 s = some I) (ok : I.Legal) (l : Large s.length w)
    (u : j ≤ lengthY I) :
    rowWork w ok j ≤ s.length*boxMax s.length w := by
  have m : (rowList I).length ≤ s.length := by simpa [rowList] using Nat.le_of_lt (rows_le h)
  exact Nat.le_trans (Input.sum_le (fun r _ => (timed_box h ok l (a:=(j,r)) u).2))
    (Nat.mul_le_mul_right _ m)

end Wiring.Phase.Guards.Front.Cost
