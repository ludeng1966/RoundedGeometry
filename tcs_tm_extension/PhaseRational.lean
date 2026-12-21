import PhaseCutPass

/-! The cleared rational comparison is performed on signed registers.
A second comparison is needed only for ties, and is charged in full. -/
open Unified
namespace Wiring.Phase.Guards.Front.Cost
open Unified.Rails.Endpoint Unified.Rails.Endpoint.Upper
open Wiring.Phase.Slices
variable {I : Instance} {s : Bits.Stream} {n : Nat} {σ : Bool} {F : Rank.Format}
variable {w : Nat} {r x y : Int} {c : Rule} {j k : Nat}
open Serial
variable {q : Rat}

def numerator (F : Rank.Format) (q : Rat) := 2*q.num*((unitOf Rat F).den:Int)
def denominator (F : Rank.Format) (q : Rat) := (q.den:Int)*(unitOf Rat F).num

def clearCells (w : Nat) (F : Rank.Format) (q : Rat) :=
  let u := unitOf Rat F
  let t := multiply w (2*q.num) u.den
  let d := multiply w q.den u.num
  ((t.1,d.1),t.2+d.2+1)

theorem clear_cells (p : formatCharge F ≤ n) (l : Large n w) (a : Small n q) :
    (clearCells w F q).1 = (numerator F q,denominator F q) ∧
      (clearCells w F q).2 ≤ 2*quantum w+3 := by
  have u := (unit_small p).reduced
  have v := a.reduced
  unfold Large at l
  have t : (2*q.num).natAbs ≤ 2^(n+1) := by rw [Nat.pow_succ]; omega
  have f := multiply_ok (fits t (by omega : n+1<w)) (y:=((unitOf Rat F).den:Int))
    (fits (by simpa using u.2 : ((unitOf Rat F).den:Int).natAbs ≤ 2^n) (by omega))
  have g := multiply_ok (x:=(q.den:Int)) (fits (by simpa using v.2 : (q.den:Int).natAbs ≤ 2^n)
    (by omega : n<w)) (fits u.1 (by omega))
  exact ⟨Prod.ext f.1 g.1,by dsimp only [clearCells]; omega⟩

def wallCells (w : Nat) (F : Rank.Format) (v : Int × Int) (i : Int) :=
  let a := tickCells w F i
  let m := add w i 1
  let b := tickCells w F m.1
  let t := add w a.1 b.1
  let z := multiply w t.1 v.2
  let h := before w v.1 z.1
  let u := before w z.1 v.1
  ((h.1,u.1),a.2+m.2+b.2+t.2+z.2+h.2+u.2+4)

def leftMax (w : Nat) := 2*tickMax w + quantum w + 6*w+15

theorem tick_code (F : Rank.Format) (i : Int) : tick F i = code F i := by
  rw [tick,fast_eq,code_eq]

theorem wall_cells (p : formatCharge F ≤ n) (l : Large n w) (a : Small n q)
    (lb : -Unified.limit F-1 ≤ r) (ub : r ≤ Unified.limit F) :
    let v := (numerator F q,denominator F q)
    let t := (code F r+code F (r+1))*v.2
    (wallCells w F v r).1 = (decide (v.1<t),decide (t<v.1)) ∧ (wallCells w F v r).2 ≤ leftMax w := by
  obtain ⟨smallN,smallD,smallV⟩ := quick_width p a lb ub
  change (numerator F q).natAbs ≤ 2^(2*n+1) at smallN
  change (denominator F q).natAbs ≤ 2^(2*n) at smallD
  change ((code F r+code F (r+1))*denominator F q).natAbs ≤ 2^(3*n+2) at smallV
  unfold Unified.limit at lb ub
  have z := rank_limit p
  have m : r.natAbs ≤ Rank.K F+1 := by omega
  have u : (r+1).natAbs ≤ Rank.K F+1 := by omega
  have f := tick_cells p l m
  have g := tick_cells p l u
  rw [tick_code] at f g
  unfold Large at l
  have b := add_ok (x:=r) (fits (n:=n) (by omega) (by omega : n<w)) (y:=1)
    (by have := small w; omega)
  have c := (tick_width p m).2.2
  have d := (tick_width p u).2.2
  have h := add_ok (fits c (by omega : n+1<w)) (fits d (by omega))
  have e : (code F r+code F (r+1)).natAbs ≤ 2^(n+2) := by rw [Nat.pow_succ]; omega
  have t := multiply_ok (fits e (by omega : n+2<w)) (fits smallD (by omega))
  have an := fits smallN (by omega : 2*n+1<w)
  have av := fits smallV (by omega : 3*n+2<w)
  have i := before_ok an av
  have j := before_ok av an
  simp only [wallCells,f.1,b.1,g.1,h.1,t.1,i.1,j.1,leftMax]
  exact ⟨trivial,by omega⟩

def leftCells (w : Nat) (F : Rank.Format) (v : Int × Int) (i : Int) :=
  let z := wallCells w F v i
  (z.1.1 || (!z.1.2 && evenFlag i),z.2)

theorem left_cells (p : formatCharge F ≤ n) (l : Large n w) (a : Small n q)
    (lb : -Unified.limit F-1 ≤ r) (ub : r ≤ Unified.limit F) :
    let v := (numerator F q,denominator F q)
    (leftCells w F v r).1 = fastLeft F v.1 v.2 r ∧ (leftCells w F v r).2 ≤ leftMax w := by
  obtain ⟨e,b⟩ := wall_cells p l a lb ub
  refine ⟨?_,b⟩
  apply Bool.eq_iff_iff.mpr
  simp [leftCells,e,low_bit,fastLeft]
  omega

end Wiring.Phase.Guards.Front.Cost
