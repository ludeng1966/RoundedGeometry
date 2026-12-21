import PhaseLevels

/-! Doubling the quotient and testing the low remainder distinguishes
grid points from the open gaps, including negative coordinates. -/
open Unified
namespace Wiring.Phase.Guards.Front.Cost
open Unified.Rails.Endpoint Unified.Rails.Endpoint.Upper
open Wiring.Phase.Slices
variable {I : Instance} {s : Bits.Stream} {n : Nat} {σ : Bool} {F : Rank.Format}
variable {w : Nat} {r x y : Int} {c : Rule} {j k : Nat}
open Serial
open Frame
variable {t : Nat}

theorem floor_abs {d : Int} (p : 0 < d) (x : Int) : (x/d).natAbs ≤ x.natAbs := by
  have e : 1 ≤ d := by omega
  have u := Int.mul_le_mul_of_nonneg_left e (show 0 ≤ (x.natAbs:Int) by omega)
  have a : -(x.natAbs:Int) ≤ x/d := by
    rw [Int.le_ediv_iff_mul_le p,Int.neg_mul];rw [Int.mul_one] at u;omega
  have b : x/d < (x.natAbs:Int)+1 := by
    rw [Int.ediv_lt_iff_lt_mul p,Int.add_mul,Int.one_mul];rw [Int.mul_one] at u;omega
  omega

def grid (w t : Nat) (x : Int) :=
  let a := Serial.shift 1 t
  let b := floorBy w x a.1
  let d := divide w a.1 w x.natAbs
  let p := minus w 0 d.1.2 0
  let h := add w (2*b.1) (if p.1.2=0 then 0 else 1)
  (h.1,a.2+b.2+d.2+p.2+h.2+2)

def gridMax (w : Nat) := 2*quantum w+6*w+10

theorem grid_ok (l : Room n w) (e : t ≤ n+1) (h : x.natAbs ≤ 2^(n+1)) :
    (grid w t x).1 = phase (pow2 t) x ∧
    (phase (pow2 t) x).natAbs ≤ 2^(n+3) ∧ (grid w t x).2 ≤ gridMax w := by
  have m := small w; have i := small (n+1)
  unfold Room at l
  have a := Serial.fits h (by omega : n+1<w)
  have b : 2^t < 2^w := Nat.pow_lt_pow_right (by decide) (by omega)
  have u : 0 < 2^t := Nat.pow_pos (by decide)
  have d := floor_ok a b u
  have g := (costs a b).2.2.2 u
  rw [divide_ok a u b] at g
  have z := borrow (show 0<2^w by omega) (Nat.lt_trans (Nat.mod_lt x.natAbs u) b)
  have v : pow2 t = ((2^t:Nat):Int) := by rw [pow2,Int.natCast_pow];rfl
  have r : (minus w 0 (x.natAbs%2^t) 0).1.2=0 ↔ pow2 t ∣ x := by
    rw [z.1,v,← Int.natAbs_dvd_natAbs,Int.natAbs_natCast,Nat.dvd_iff_mod_eq_zero]
    omega
  have p := floor_abs (pos2 t) x
  have y : (2*(x/pow2 t)).natAbs ≤ 2^(n+2) := by rw [Nat.pow_succ];omega
  have f := add_ok (Serial.fits y (by omega : n+2<w))
    (y:=if pow2 t ∣ x then 0 else 1) (by split <;> omega)
  rw [← v] at d
  simp only [grid,shift_ok,Nat.one_mul,d.1,divide_ok a u b,z.2.2,r,f.1,phase,gridMax]
  dsimp only at g
  exact ⟨trivial,by
    rw [Nat.pow_succ]
    have h' : 0 < (2:Nat)^(n+2) := Nat.pow_pos (by decide)
    apply Nat.le_trans (Int.natAbs_add_le ..)
    split <;> omega,by omega⟩

def phaseAt (w : Nat) (g : Input) (t i : Nat) :=
  let p := positionCells w g.fmt g.origin i
  let v := grid w t p.1
  (v.1,p.2+v.2+1)

def phaseMax (w : Nat) := posMax w+gridMax w+1

theorem phase_at (h : readBits3 s = some I) (ok : I.Legal) (l : Room s.length w)
    (e : t ≤ s.length+1) (u : j ≤ H I) :
    let g := extract I
    (phaseAt w g t j).1 = phase (pow2 t) (g.Y j) ∧
    (phase (pow2 t) (g.Y j)).natAbs ≤ 2^(s.length+3) ∧ (phaseAt w g t j).2 ≤ phaseMax w := by
  have p : formatCharge (fmt I) ≤ s.length := read_charge h 0
  have a : (extract I).origin.natAbs ≤ Rank.K (fmt I)+1 := by
    simpa only [kRank,Input.anchor,Int.natCast_zero,Int.add_zero] using
      (anchor_width ok (j:=0) (Nat.zero_le _))
  have b : ((extract I).origin+j).natAbs ≤ Rank.K (fmt I)+1 :=
    anchor_width ok (j:=j) (Nat.le_trans u (Nat.le_max_right ..))
  have z := position_cells p l.large a b
  have i := grid_ok l e (tick_width p b).2.1
  change (positionCells w (extract I).fmt (extract I).origin j).1 = (extract I).Y j ∧
    (positionCells w (extract I).fmt (extract I).origin j).2 ≤ posMax w at z
  simp only [phaseAt,z.1]
  exact ⟨i.1,i.2.1,Nat.add_le_add_right (Nat.add_le_add z.2 i.2.2) _⟩

def latticeCells (w : Nat) (g : Input) (a t i : Nat) :=
  let x := phaseAt w g t i
  let y := phaseAt w g t a
  let z := add w x.1 (-y.1)
  (z.1.toNat,x.2+y.2+z.2+1)

def latticeMax (w : Nat) := 2*phaseMax w+2*w+4

theorem lattice_cells {a m : Nat} (h : readBits3 s = some I) (ok : I.Legal)
    (l : Room s.length w) (e : t ≤ s.length+1) (u : a+m ≤ H I) :
    Labelled w (latticeMax w) a m (latticeCells w (extract I) a t) ((extract I).lattice a t) := by
  intro i _ hi
  have x := phase_at h ok l e (j:=i) (by omega)
  have y := phase_at h ok l e (j:=a) (by omega)
  unfold Room at l
  have f := add_ok (Serial.fits x.2.1 (by omega : s.length+3<w))
    (y:=-phase (pow2 t) ((extract I).Y a)) (by rw [Int.natAbs_neg]; exact Serial.fits y.2.1 (by omega))
  simp only [latticeCells,x.1,y.1,f.1,latticeMax]
  refine ⟨rfl,Serial.fits (n:=s.length+4) ?_ (by omega),by omega⟩
  unfold Input.lattice
  rw [Nat.pow_succ]; omega

def gridRuns (w : Nat) (g : Input) (a t m : Nat) :=
  partitionClock w (latticeCells w g a t) 35 a m

def gridCost (w : Nat) := 1+35*partPrice w (latticeMax w)

theorem grid_runs {a m : Nat} (h : readBits3 s = some I) (ok : I.Legal)
    (l : Room s.length w) (e : t ≤ s.length+1) (u : a+m ≤ H I) :
    let R := Input.partitionBy ((extract I).lattice a t) 35 a m
    (gridRuns w (extract I) a t m).1 = R ∧ (gridRuns w (extract I) a t m).2 ≤ gridCost w ∧
    ∀ r ∈ R, r.start+r.seams ≤ H I := by
  have b := y_bits h ok l
  have v := partition_clock (lattice_cells h ok l e u) (by omega) (by unfold Room at l;omega)
    ((extract I).lattice_rise a t) 35
  have aux (label : Nat → Nat) (k j n : Nat) (l : j+n ≤ H I) :
      let R := Input.partitionBy label k j n
      R.length ≤ k ∧ ∀ r ∈ R, r.start+r.seams ≤ H I := by
    induction k generalizing j n with
    | zero => simp [Input.partitionBy]
    | succ k ih =>
      rw [Input.partitionBy]
      dsimp only
      split
      · have z := ih (j+(Input.seekBy label j n).1+1)
          (n-(Input.seekBy label j n).1-1) (by omega)
        refine ⟨Nat.succ_le_succ z.1,?_⟩
        intro r m
        rcases List.mem_cons.mp m with rfl|m
        · dsimp only;omega
        exact z.2 r m
      simp [l]
  have c := aux ((extract I).lattice a t) 35 a m u
  exact ⟨v.1,Nat.le_trans v.2 (Nat.add_le_add_left (Nat.mul_le_mul_right _ c.1) _),c.2⟩

end Wiring.Phase.Guards.Front.Cost
