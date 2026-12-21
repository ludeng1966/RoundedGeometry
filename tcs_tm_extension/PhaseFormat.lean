import PhaseExecute

/-! The constants referenced by the arithmetic are computable using
shifts, one product and normalization. These routines also give a
charge if a constant is reconstructed instead of read from a cache. -/
open Lean.Grind Std RN open Unified
namespace Wiring.Phase.Guards.Front.Cost
open Unified.Rails.Endpoint Unified.Rails.Endpoint.Upper
open Wiring.Phase.Slices
variable {I : Instance} {s : Bits.Stream} {n : Nat} {σ : Bool} {F : Rank.Format}
variable {w : Nat}

def scaleCells (w : Nat) (F : Rank.Format) :=
  let z := Serial.add w F.lo (-(F.p:Int))
  let a := Serial.shift 1 z.1.toNat
  let b := Serial.shift 1 (-z.1).toNat
  let u := Serial.rational w a.1 b.1
  (u.1,z.2+a.2+b.2+u.2+1)

def scaleMax (w : Nat) := Serial.partsMax w+4*w+9

theorem scale_cells (l : Room n w) (p : formatCharge F ≤ n) :
    (scaleCells w F).1 = some (unitOf Rat F) ∧
    (scaleCells w F).2 ≤ scaleMax w := by
  have := Serial.small w
  unfold Room at l;unfold formatCharge at p
  have t := Serial.add_ok (x:=F.lo) (y:=-(F.p:Int)) (w:=w) (by omega) (by omega)
  let x := (F.lo-(F.p:Int)).toNat
  let y := (-(F.lo-(F.p:Int))).toNat
  have u : x≤w ∧ y≤w := by unfold x y;omega
  have a : 2^x < 2^w := Nat.pow_lt_pow_right (by decide) (by unfold x;omega)
  have b : 2^y < 2^w := Nat.pow_lt_pow_right (by decide) (by unfold y;omega)
  have f := Serial.rational_ok (x:=((2^x:Nat):Int)) (by rw [Int.natAbs_natCast];exact a) b
  have g : (2:Nat)^y ≠0 := Nat.ne_of_gt (Nat.pow_pos (by decide))
  have e : Rat.divInt ((2^x:Nat):Int) ((2^y:Nat):Int) = unitOf Rat F := by
    rw [Rat.divInt_eq_div,Int.natCast_pow,Int.natCast_pow,show ((2:Nat):Int)=2 by rfl,
      Rat.intCast_pow,Rat.intCast_pow,Rat.intCast_ofNat]
    rfl
  have z : F.lo + -(F.p:Int) = F.lo - F.p := rfl
  unfold x y at *
  simp only [scaleCells,t.1,z,Serial.shift_ok,Nat.one_mul,f.1,g,↓reduceIte,e,scaleMax]
  exact ⟨trivial,by omega⟩

def formatCells (w : Nat) (F : Rank.Format) :=
  let e := Serial.cut w F.p 1
  let b := Serial.shift 1 e.1
  let z := Serial.add w F.hi (-F.lo)
  let t := Serial.plus w z.1.toNat 2 0
  let g := Serial.times w b.1 w t.1
  let k := Serial.cut w g.1 1
  let u := scaleCells w F
  ((b.1,k.1,u.1),e.2+b.2+z.2+t.2+g.2+k.2+u.2+1)

def formatMax (w : Nat) := 6*w+11+Serial.quantum w+scaleMax w

theorem format_cells (l : Room n w) (p : formatCharge F ≤ n) :
    (formatCells w F).1 = (Rank.B F,Rank.K F,some (unitOf Rat F)) ∧
    (formatCells w F).2 ≤ formatMax w := by
  have f := scale_cells l p
  have d := (block_width p l.large).2.1
  have b := rank_limit p
  have := Serial.small w
  unfold Room at l;unfold formatCharge at p
  have e := Serial.cut_ok (show F.p<2^w by omega) (show 1<2^w by omega)
  have z := Serial.add_ok (x:=F.hi) (y:=-F.lo) (w:=w) (by omega) (by omega)
  have y := Serial.plus_ok (show (F.hi-F.lo).toNat < 2^w by omega)
    (show 2<2^w by omega) (Nat.zero_le 1)
  have q : (F.hi-F.lo).toNat+2 < 2^w := by omega
  have t := Serial.times_ok d q (Nat.le_refl _)
  have r := (Serial.costs d q).2.2.1
  rw [t] at r; dsimp only at r
  have a : Rank.B F*((F.hi-F.lo).toNat+2) < 2^w :=
    Serial.fits (n:=n) (by unfold Rank.K at b;omega) (by omega)
  have k := Serial.cut_ok a (show 1<2^w by omega)
  have u : (2:Nat)^(F.p-1) = Rank.B F := rfl
  simp only [formatCells,e,Serial.shift_ok,Nat.one_mul,u,z.1,show F.hi+-F.lo=F.hi-F.lo by rfl,
    y,Nat.add_zero,t,k,f.1,formatMax]
  exact ⟨rfl,by omega⟩

end Wiring.Phase.Guards.Front.Cost
