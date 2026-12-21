import PhaseBlocks

/-! The decision between sweeping and sharing is itself computed
with bounded binary registers. The clock pays for the actual power,
product, affine terms and comparison. -/
open Unified
namespace Wiring.Phase.Guards.Front.Cost
open Unified.Rails.Endpoint Unified.Rails.Endpoint.Upper
open Wiring.Phase.Slices
variable {I : Instance} {s : Bits.Stream} {n : Nat} {σ : Bool} {F : Rank.Format}
variable {w : Nat} {r x y : Int} {c : Rule} {j k : Nat}
open Serial

def binaryLength (w : Nat) : Nat → Nat → Nat × Nat
  | 0,_ => (1,1)
  | k+1,m =>
    let q := minus w m 2 0
    if q.1.2=0 then
      let t := binaryLength w k (m/2)
      let a := plus w t.1 0 1
      (a.1,q.2+t.2+a.2+1)
    else (1,q.2+1)

theorem binary_length {m : Nat} (p : 2 ≤ w) (u : m < 2^k) (l : k ≤ w) :
    (binaryLength w k m).1 = steps m ∧ (binaryLength w k m).2 ≤ 1+k*(2*w+3) := by
  have g := Serial.small w
  induction k generalizing m with
  | zero =>
    rw [Nat.pow_zero] at u
    simp [show m=0 by omega,steps,binaryLength]
  | succ k ih =>
    have b := borrow (Serial.lift u l) (show 2 < 2^w by omega)
    rw [Nat.pow_succ] at u
    have h := ih (m:=m/2) (by omega) (by omega)
    have e : (m/2).log2 < k+1 := by
      by_cases a : m/2=0
      · simp [a]
      have v := (Nat.log2_lt a).mpr (show m/2<2^k by omega)
      omega
    have f := plus_ok (show steps (m/2) < 2^w by unfold steps;omega)
      (show 0 < 2^w by omega) (Nat.le_refl 1)
    simp only [binaryLength,b.1,b.2.2,h.1,f,Nat.add_zero,Nat.succ_mul k]
    unfold steps
    rw [Nat.log2_def m];split <;> simp only [true_and] <;> omega

def chooseCells (w n m k d : Nat) :=
  let a := raiseSmall w 70 d
  let b := plus w (2*k) 281 0
  let c := times w (2*b.1) w a.1
  let z := plus w c.1 4 0
  let h := times w m w z.1
  let e := minus w h.1 (2*n) 0
  (decide (e.1.2=0),a.2+b.2+c.2+z.2+h.2+e.2+4)

def chooseMax (n w : Nat) := 1+4*n*stepRate w+3*(w+1)+2*quantum w+4

theorem choose_cells (h : readBits3 s = some I) (ok : I.Legal) :
    let w := width s.length
    let z := chooseCells w (H I) (spans I) (steps (H I)) (depth I)
    z.1 = decide (2*H I ≤ goalCost I) ∧ z.2 ≤ chooseMax s.length w := by
  let w := width s.length
  have r := span_bound h ok
  have big : goalCost I < 2^w := Serial.lift (budget_bits h ok) (by unfold w width;omega)
  have e := (y_bound h ok).1
  have top : 2*H I < 2^w :=
    Serial.lift (n:=s.length+2) (by rw [Nat.pow_succ];omega) (by unfold w width;omega)
  have small : spans I < 2^w :=
    Serial.fits (Nat.le_trans r (run_bits _)) (by unfold w width;omega)
  have u : 0 < spans I := Input.run_count_pos ..
  have b := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left _ u)
    (show spans I*(2*(2*steps (H I)+281)*70^depth I+4) < 2^w from big)
  have z := Nat.le_mul_of_pos_left (70^depth I) (show 0 < 2*(2*steps (H I)+281) by omega)
  have y := Nat.le_mul_of_pos_right (2*(2*steps (H I)+281))
    (show 0 < 70^depth I from Nat.pow_pos (by decide))
  have a := choice_bits h ok
  have p := plus_ok (show 2*steps (H I) < 2^w by omega) (show 281<2^w by omega) (Nat.zero_le 1)
  have f := times_ok (show 2*(2*steps (H I)+281)<2^w by omega)
    (show 70^depth I < 2^w by omega) (Nat.le_refl _)
  have g := plus_ok (show 2*(2*steps (H I)+281)*70^depth I < 2^w by omega)
    (show 4 < 2^w by omega) (Nat.zero_le 1)
  have m := times_ok small b (Nat.le_refl _)
  have q := borrow big top
  have t := (costs small b).2.2.1
  rw [m] at t
  change (chooseCells w (H I) (spans I) (steps (H I)) (depth I)).1 = _ ∧
    (chooseCells w (H I) (spans I) (steps (H I)) (depth I)).2 ≤ chooseMax _ w
  unfold w at *
  unfold goalCost at q ⊢
  simp only [chooseCells,a.1,p,f,g,m,Nat.add_zero,q.1,q.2.2,chooseMax]
  exact ⟨trivial,by dsimp only at t;omega⟩

end Wiring.Phase.Guards.Front.Cost
