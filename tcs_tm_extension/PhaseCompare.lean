import PhaseCore

/-! The two wall comparison flags retain equality. They are sufficient
to determine the closed flanks, interior choices and clipped faces. -/
open Lean.Grind Std RN open Unified
namespace Wiring.Phase.Guards.Front.Cost
open Unified.Rails.Endpoint Unified.Rails.Endpoint.Upper
open Wiring.Phase.Slices
variable {I : Instance} {s : Bits.Stream} {n : Nat} {σ : Bool} {F : Rank.Format}
variable {w : Nat} {q z : Rat} {r : Int}

def less (w : Nat) (x y : Rat) :=
  let a := Serial.multiply w x.num y.den
  let b := Serial.multiply w y.num x.den
  let c := Serial.before w a.1 b.1
  (c.1,a.2+b.2+c.2+1)

def lessMax (w : Nat) := 2*Serial.quantum w+w+5

theorem less_ok (l : Large n w) (a : Small n q) (b : Small n z) :
    (less w q z).1 = decide (q < z) ∧ (less w q z).2 ≤ lessMax w := by
  unfold Large at l
  have x := a.reduced; have y := b.reduced
  have p : (q.den:Int).natAbs ≤ 2^n := by simpa using x.2
  have t : (z.den:Int).natAbs ≤ 2^n := by simpa using y.2
  have u := Serial.multiply_ok (Serial.fits x.1 (by omega : n<w)) (Serial.fits t (by omega))
  have v := Serial.multiply_ok (Serial.fits y.1 (by omega : n<w)) (Serial.fits p (by omega))
  have g := Serial.before_ok (Serial.fits (nat_prod x.1 t) (by omega : n+n<w))
    (Serial.fits (nat_prod y.1 p) (by omega))
  simp only [less,u.1,v.1,g.1,lessMax]
  exact ⟨decide_eq_decide.mpr (Rat.lt_iff ..).symm,by omega⟩

def compareWall (w : Nat) (F : Rank.Format) (q : Rat) (r : Int) :=
  let t := clearCells w F q
  let u := wallCells w F t.1 r
  (u.1,t.2+u.2+1)

def wallMax (w : Nat) := 2*Serial.quantum w+leftMax w+4

theorem compare_eq (F : Rank.Format) (q : Rat) (r : Int) :
    let t := (code F r+code F (r+1))*denominator F q
    (numerator F q<t ↔ q<Unified.cut F r) ∧
      (t<numerator F q ↔ Unified.cut F r<q) := by
  have m : 2*Unified.cut F r = ((code F r+code F (r+1):Int) : Rat)*unitOf Rat F := by
    simp only [Unified.cut,value,projected,Mixed.Format.value,Rat.intCast_add,Semiring.right_distrib]
    grind
  obtain ⟨a,b⟩ := compare_cleared q (unitOf Rat F) (code F r+code F (r+1))
  rw [← m] at a b
  dsimp only [numerator,denominator]
  have x : 2*q < 2*Unified.cut F r ↔ q < Unified.cut F r := by grind
  have y : 2*q = 2*Unified.cut F r ↔ q = Unified.cut F r := by grind
  rw [x] at a
  rw [y] at b
  refine ⟨a,?_⟩
  have rev (i j : Int) : j<i ↔ ¬(i<j ∨ i=j) := by omega
  rw [rev,a,b]
  grind

theorem compare_wall (p : formatCharge F ≤ n) (l : Large n w) (a : Small n q)
    (lb : -Unified.limit F-1 ≤ r) (ub : r ≤ Unified.limit F) :
    (compareWall w F q r).1 = (decide (q<Unified.cut F r),decide (Unified.cut F r<q)) ∧
      (compareWall w F q r).2 ≤ wallMax w := by
  have i := clear_cells p l a
  have j := wall_cells p l a lb ub
  have g := compare_eq F q r
  simp only [compareWall,i.1,j.1,g.1,g.2,wallMax]
  exact ⟨trivial,by omega⟩

def tied (r : Bool × Bool) := !(r.1 || r.2)

theorem tie_ok (q t : Rat) : tied (decide (q<t),decide (t<q)) = decide (q=t) := by
  apply Bool.eq_iff_iff.mpr
  simp [tied]
  grind

end Wiring.Phase.Guards.Front.Cost
