import PhaseFormat

/-! Total source-level clock. A clock tick is a serial bit cell,
a list step or a bounded record operation. Reading a boundary pair
may require four row lookups. A record step is priced for a full
linear scan, comparison of the fixed 3-coordinate records and format
reconstruction. This convention deliberately overcharges bit cells.
The cost component is an observer and is never read by the algorithm. -/
open Unified
namespace Wiring.Phase.Guards.Front.Cost
open Unified.Rails.Endpoint Unified.Rails.Endpoint.Upper
open Wiring.Phase.Slices
variable {I : Instance} {s : Bits.Stream} {n : Nat} {σ : Bool} {F : Rank.Format}
open Meter

def runBits (σ : Bool) (s : Bits.Stream) : Option Output × Nat :=
  let z := SerialRead.decode s
  match z.1 with
  | none => (none,z.2+1)
  | some I =>
    let v := validate (width s.length) I
    if v.1 then
      let r := execute s.length I σ
      (some r.1,z.2+v.2+r.2+3)
    else (none,z.2+v.2+2)

def slot (n : Nat) :=
  let w := width n
  1 + (4*(n+1)+256)*(Serial.stepRate w+formatMax w+2*w+10)

def bitCharge (σ : Bool) (s : Bits.Stream) := (runBits σ s).2*slot s.length

def startMax (n : Nat) := SerialRead.decodeMax n+validateMax n (width n)+3
def cycleMax (n d : Nat) := startMax n + executionMax n d
def bitMax (n d : Nat) := cycleMax n d*slot n

theorem run_ok (h : readBits3 s = some I) (ok : I.Legal) (σ : Bool) :
    (runBits σ s).1 = some (solve ok σ) ∧
    (runBits σ s).2 ≤ cycleMax s.length (plan I).cost := by
  have f := SerialRead.decode_ok s
  have v := validate_ok h (room s.length)
  have t := execute_ok h ok σ
  simp only [runBits,f.1,h,v.1.mpr ok,↓reduceIte,t.1,cycleMax,startMax]
  exact ⟨trivial,by omega⟩

theorem run_none (σ : Bool) (h : ¬ ∃ I, readBits3 s = some I ∧ I.Legal) :
    (runBits σ s).1 = none ∧ bitCharge σ s ≤ startMax s.length*slot s.length := by
  have f := SerialRead.decode_ok s
  suffices a : (runBits σ s).1 = none ∧ (runBits σ s).2 ≤ startMax s.length from
    ⟨a.1,Nat.mul_le_mul_right _ a.2⟩
  cases e : readBits3 s with
  | none =>
    simp only [runBits,f.1,e,startMax]
    exact ⟨trivial,by omega⟩
  | some I =>
    have v := validate_ok e (room s.length)
    have g : ¬ (validate (width s.length) I).1 :=
      fun x => h ⟨I,e,v.1.mp x⟩
    simp only [runBits,f.1,e,g,Bool.false_eq_true,↓reduceIte,startMax]
    exact ⟨trivial,by omega⟩

theorem run_exact (σ : Bool) (s : Bits.Stream) :
    (runBits σ s).1 = cachedBits σ s := by
  rw [cachedBits_eq]
  by_cases h : ∃ I, readBits3 s = some I ∧ I.Legal
  · obtain ⟨I,h,ok⟩ := h
    rw [(run_ok h ok σ).1]
    simp [solveBits,h,(Classify.legal_iff _).mpr ok]
  rw [(run_none σ h).1,(no_answer s σ).mpr h]

theorem charge_ok (h : readBits3 s = some I) (ok : I.Legal) (σ : Bool) :
    bitCharge σ s ≤ bitMax s.length (plan I).cost :=
  Nat.mul_le_mul_right _ (run_ok h ok σ).2

def frontFee (n : Nat) :=
  let w := width n
  startMax n + setupMax n w + prepareMax n w + jobMax n w +
    1 + Stack.finalizeMax (alphabet n) w + n + 10

def nodeFee (n : Nat) :=
  let w := width n
  4*jobMax n w + corePrice n w

def polynomial (n : Nat) := (frontFee n + 571*nodeFee n)*slot n

theorem affine (n d : Nat) : cycleMax n d = frontFee n + d*nodeFee n := by
  simp only [cycleMax,executionMax,compilerMax,coreMax,frontFee,nodeFee,Nat.add_mul,Nat.mul_add,
    Nat.one_mul,Nat.mul_assoc]
  rw [Nat.mul_left_comm d 4]
  omega

theorem bill_volume (I : Instance) (n : Nat) :
    bitMax n (plan I).cost ≤ volume I * polynomial n := by
  unfold bitMax polynomial
  rw [affine,← Nat.mul_assoc]
  apply Nat.mul_le_mul_right
  rw [Nat.mul_add,← Nat.mul_assoc (volume I) 571,Nat.mul_comm (volume I) 571]
  exact Nat.add_le_add (Nat.le_mul_of_pos_left _ (volume_pos I))
    (Nat.mul_le_mul_right _ (plan_volume I))

theorem volume_charge (h : readBits3 s = some I) (ok : I.Legal) (σ : Bool) :
    bitCharge σ s ≤ volume I * polynomial s.length :=
  Nat.le_trans (charge_ok h ok σ) (bill_volume I _)

theorem fixed_charge (h : readBits3 s = some I) (ok : I.Legal) (σ : Bool)
    {d : Nat} (u : depth I ≤ d) :
    bitCharge σ s ≤ bitMax s.length (fixedMax s.length d) := by
  apply Nat.le_trans (charge_ok h ok σ)
  simp only [bitMax,affine]
  exact Nat.mul_le_mul_right _ (Nat.add_le_add_left
    (Nat.mul_le_mul_right _ (fixed_depth h ok u)) _)

end Wiring.Phase.Guards.Front.Cost
