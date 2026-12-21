import PhaseTraverse

/-! The clocked solver on a given plan. At a seam, the cost includes
two row scans, their exact arithmetic charges and the closure clock.
Subsequent joins do not consult the input ranks. -/
open Lean.Grind Std RN open Unified
namespace Wiring.Phase.Guards.Front.Cost
open Unified.Rails.Endpoint Unified.Rails.Endpoint.Upper
open Wiring.Phase.Slices
variable {I : Instance} {s : Bits.Stream} {n : Nat} {σ : Bool} {F : Rank.Format}
open Meter Stack
variable {w j : Nat} {b : Bool} {a : Tag I}

def alphabet (n : Nat) := 3*n+2

theorem alphabet_ok (h : readBits3 s = some I) :
    fields (rowList I) (alphabet s.length) := by
  apply fields_size
  have := rows_le h
  simp only [rowList,List.length_finRange,alphabet]
  omega

theorem stack_limit (h : readBits3 s = some I) (ok : I.Legal) (l : Large s.length w) :
    Limit (alphabet s.length) (lengthY I) w := by
  have u := (y_bound h ok).2
  have m : alphabet s.length < 2^(s.length+2) := by
    rw [Nat.pow_succ,Nat.pow_succ]
    have := Serial.small s.length; unfold alphabet;omega
  have g := Nat.mul_lt_mul_of_lt_of_lt u m
  rw [← Nat.pow_add] at g
  unfold Large at l
  exact ⟨Serial.lift u (by omega),Serial.lift m (by omega),Serial.lift g (by omega)⟩

def packet (w : Nat) (ok : I.Legal) (σ : Bool) (p : Palette) (j : Nat) :=
  let data := store w ok σ p j
  let z := baseClock (rowList I) (ask σ p data.1)
  Packet.mk 1 (some z.1) (data.2+z.2+2*(I.body.words.length+1)+1)

def leafMax (n w : Nat) := 2*(n*boxMax n w)+baseMax (alphabet n)+2*(n+1)+1

theorem packet_ok (h : readBits3 s = some I) (ok : I.Legal) (l : Large s.length w)
    (σ : Bool) (u : j < lengthY I) :
    (packet w ok σ (palette I σ) j).sound (alphabet s.length) 1
      (some (leaf ok σ ((extract I).seam j))) (leafMax s.length w) := by
  obtain ⟨a,b⟩ := store_ok h ok l σ (palette I σ) u
  have e : (store w ok σ (palette I σ) j).1 = book I σ j := funext a
  have z := base_bound (alphabet_ok h) (test ok σ ((extract I).seam j))
  rw [Meter.base_exact] at z
  have := rows_le h
  simp only [packet,Packet.sound,e,ask_ok ok σ u,Meter.base_exact,leafMax]
  refine ⟨trivial,rfl,⟨by decide,z.1,?_⟩,by omega⟩
  change 0 + alphabet s.length ≤ 1 * alphabet s.length
  simp

def core (w : Nat) (ok : I.Legal) (σ : Bool) (p : Palette) :=
  let data := tour (rowList I) w (packet w ok σ p) 0 (plan I)
  let z := finalize (rowList I) w data.val
  (z.1,data.cells+z.2)

def corePrice (n w : Nat) := price (alphabet n) w (leafMax n w)
def coreMax (n w d : Nat) := 1+d*corePrice n w + finalizeMax (alphabet n) w

theorem core_ok (h : readBits3 s = some I) (ok : I.Legal) (l : Large s.length w) (σ : Bool) :
    (core w ok σ (palette I σ)).1 = solve ok σ ∧
    (core w ok σ (palette I σ)).2 ≤ coreMax s.length w (plan I).cost := by
  have L := stack_limit h ok l
  have f := alphabet_ok h
  have t := tour_ok f L (fun j u => packet_ok h ok l σ (j:=j) u) (plan I)
    (j:=0) (by simp [(plan_spec I).1])
  have e := offset_correct (g:=extract I) (n:=lengthY I) (rowList I) (leaf ok σ)
    (fun i => leaf ok σ ((extract I).seam i)) (fun _ _ => rfl) (plan I)
    (by omega) (plan_spec I).1
  have a : (plan I).trace.length = lengthY I := by rw [(plan_spec I).1,Input.word_length]
  rw [a,e] at t
  obtain ⟨_,v,b,c⟩ := t
  have g := finalize_ok f L b
  simp only [core,v]
  exact ⟨g.1,Nat.add_le_add c g.2⟩

end Wiring.Phase.Guards.Front.Cost
