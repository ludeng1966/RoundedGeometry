import SerialReader

/-! Clock the prefix codecs used by the paper. The sign-magnitude
fields allow nonminimal encodings and the binary length can be zero. -/
namespace Unified.Rails.Endpoint.SerialRead
open Bits Upper
variable {α β : Type} {A : Codec α} {B : Codec β} {f : Reader α} {g : Reader β}
variable {n m a b : Nat} {s t : Stream}

def runUnary : Reader Nat
  | [] => (none,1)
  | false::s => (some (0,s),1)
  | true::s =>
    let p := runUnary s
    (p.1.map fun v => (v.1+1,v.2),p.2+1)

theorem run_unary (s : Stream) :
    (runUnary s).1=unaryGet s ∧ Suffix s (unaryGet s) ∧ (runUnary s).2 ≤ s.length+1 := by
  induction s with
  | nil => exact ⟨rfl,trivial,Nat.le_refl _⟩
  | cons b s ih =>
    cases b
    · exact ⟨rfl,Nat.le_succ _,by rw [runUnary];dsimp only;omega⟩
    obtain ⟨e,r,u⟩ := ih
    cases z : unaryGet s with
    | none =>
      simp only [runUnary,e,z,Option.map_none,unaryGet,bind,Option.bind,Suffix,List.length_cons]
      exact ⟨trivial,trivial,by omega⟩
    | some v =>
      obtain ⟨x,t⟩ := v
      rw [z] at r
      simp only [runUnary,e,z,Option.map_some,unaryGet,bind,Option.bind,List.length_cons]
      exact ⟨rfl,Nat.le_trans r (Nat.le_succ _),by omega⟩

theorem unary_ok (n : Nat) : Sim n runUnary unary (n+1) := by
  intro s l
  obtain ⟨e,r,p⟩ := run_unary s
  exact ⟨e,r,by omega⟩

def getBits : Nat → Reader Nat
  | 0,s => (some (0,s),1)
  | _+1,[] => (none,1)
  | k+1,b::s =>
    let p := getBits k s
    (p.1.map fun v => (2*v.1+if b then 1 else 0,v.2),p.2+1)

theorem get_bits (k : Nat) (s : Stream) :
    (getBits k s).1 = readBits k s ∧ Suffix s (readBits k s) ∧ (getBits k s).2 ≤ s.length+1 := by
  induction k generalizing s with
  | zero => exact ⟨rfl,Nat.le_refl _,by dsimp only [getBits];omega⟩
  | succ k ih =>
    cases s with
    | nil => exact ⟨rfl,trivial,Nat.le_refl _⟩
    | cons b s =>
      obtain ⟨e,r,u⟩ := ih s
      cases z : readBits k s with
      | none =>
        simp only [getBits,e,z,Option.map_none,readBits,bind,Option.bind,Suffix,List.length_cons]
        exact ⟨trivial,trivial,by omega⟩
      | some v =>
        obtain ⟨x,t⟩ := v
        rw [z] at r
        simp only [getBits,e,z,Option.map_some,readBits,bind,Option.bind,List.length_cons]
        exact ⟨rfl,Nat.le_trans r (Nat.le_succ _),by omega⟩

def getBin : Reader Nat := fun s =>
  let u := runUnary s
  match u.1 with
  | none => (none,u.2+1)
  | some (k,t) =>
    let v := getBits k t
    (v.1,u.2+v.2+1)

def binMax (n : Nat) := 2*n+3

theorem binary_ok (n : Nat) : Sim n getBin binary (binMax n) := by
  intro s l
  obtain ⟨e,q,u⟩ := run_unary s
  cases h : unaryGet s with
  | none =>
    simp only [getBin,e,h,binary,unary,bind,Option.bind,Suffix,binMax]
    exact ⟨trivial,trivial,by omega⟩
  | some v =>
    obtain ⟨k,t⟩ := v
    rw [h] at q
    change t.length ≤ s.length at q
    obtain ⟨d,a,b⟩ := get_bits k t
    simp only [getBin,e,h,binary,unary,bind,Option.bind,d,binMax]
    refine ⟨trivial,?_,by omega⟩
    cases v : readBits k t with
    | none => trivial
    | some => rw [v] at a;exact Nat.le_trans a q

def intMax (n : Nat) := 1+binMax n+1+1+1
def ratMax (n : Nat) := (intMax n+binMax n+1)+(Serial.partsMax n+3)+1

def getRat (n : Nat) : Reader Rat :=
  convert (both (signRead getBin) getBin) (fun p => Serial.rational n p.1 p.2)

theorem rat_ok (n : Nat) : Sim n (getRat n) rational (ratMax n) := by
  unfold getRat rational
  apply convert_ok (a:=intMax n+binMax n+1) (b:=Serial.partsMax n+3)
    (both_ok (sign_ok (binary_ok n)) (binary_ok n))
  intro s t x l h
  obtain ⟨_,p,q⟩ := Bounds.pair (integer_bound n) (binary_bound n) l h
  exact Serial.rational_ok p q

end Unified.Rails.Endpoint.SerialRead
