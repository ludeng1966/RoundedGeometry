import NodeRecords
import NodeStream
import RailBounds

/-! Each node of the actual array admits a scratch encoding of at
most 125(s+1)^3 bits. There is no loss even from truncating the
intermediate sealed counts to the machine's 2s+3-bit width. -/
open Lean.Grind Std RN Unified
namespace Wiring.Phase.Guards.Front
open Wiring.Phase.Slices DAG Unified.Rails.Endpoint
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
variable {I : Instance} {s : Bits.Stream} {σ : Bool}

open Uniform.Border

def resultAt (I : Instance) (σ : Bool) (i : Nat) :=
  let single := fastLeaf I σ (faces I) (H I) (probeFlag I σ) (extract I).marks
  Graph.peek (Graph.summaries (rowList I) single) (circuit I).code i

theorem at_root (I : Instance) (σ : Bool) :
    readResult (resultAt I σ (circuit I).addr)=replay I σ (circuit I) := by
  rw [replay,withMemo_eq]
  rfl

theorem cap_sealed (h : readBits3 s=some I) (ok : I.Legal) :
    lengthY I * Cost.alphabet s.length < 2^(2*s.length+3) := by
  have u := (Cost.y_bound h ok).2
  have m : Cost.alphabet s.length < 2^(s.length+2) := by
    rw [Nat.pow_succ,Nat.pow_succ]
    have := Serial.small s.length; unfold Cost.alphabet;omega
  have p := Nat.mul_lt_mul_of_lt_of_lt u m
  rwa [← Nat.pow_add,show s.length+1+(s.length+2)=2*s.length+3 by omega] at p

theorem node_summary (h : readBits3 s=some I) (ok : I.Legal) (σ : Bool)
    (i : Nat) (a : i≤(circuit I).code.size) :
    Short (resultAt I σ i) ∧ (contents (resultAt I σ i)).closed < 2^(2*s.length+3) := by
  have c := Graph.capped_build (plan I)
  rw [(plan_spec I).1,Input.word_length] at c
  let f := fastLeaf I σ (faces I) (H I) (probeFlag I σ) (extract I).marks
  have b := Cost.alphabet_ok h
  have L := Cost.stack_limit h ok (Cost.wide _)
  have z (j) (u : j<lengthY I) : Graph.Sound (Cost.alphabet s.length) 1 (some (f j)) := by
    unfold f
    rw [fastLeaf_eq ok σ j u]
    let r := test ok σ ((extract I).seam j)
    have t := (Meter.base_bound b r).1
    rw [Meter.base_exact] at t
    exact ⟨short_base r,by decide,t,by change 0+_≤1*_;simp⟩
  have t := Graph.sound_table b L z (circuit_safe I).1 c i a
  exact ⟨t.1,t.sealed (c i a) (cap_sealed h ok)⟩

theorem cubic_record (n : Nat) : cellCap n (2*n+3) ≤ 125*(n+1)^3 := by
  have g := Nat.mul_le_mul_left ((2*n+2)^2)
    (show 2*(3*(n+2)+1)+1 ≤ 15*(n+1) by omega)
  have e : (2*n+2)^2 * (15*(n+1)) = 60*(n+1)^3 := by
    rw [show 2*n+2=2*(n+1) by omega,Nat.mul_pow,Nat.mul_mul_mul_comm,Nat.pow_succ (n+1) 2]
  rw [e] at g
  have y := Nat.pow_le_pow_right (show 0<n+1 by omega) (show 1≤3 by decide)
  rw [Nat.pow_one] at y
  unfold cellCap relationCap
  omega

theorem node_storage (h : readBits3 s=some I) (ok : I.Legal) (σ : Bool)
    (i : Nat) (a : i≤(circuit I).code.size) :
    let p := resultAt I σ i
    let k := 2*s.length+3
    (contents p).closed < 2^k ∧ (record k p).length ≤ 125*(s.length+1)^3 ∧
    ∀ q, (contents q).closed < 2^k → record k p=record k q → p=q := by
  obtain ⟨u,b⟩ := node_summary h ok σ i a
  exact ⟨b,Nat.le_trans (cellWidth u _) (Nat.le_trans
    (Uniform.Rail.Engine.cap_increases (Nat.le_of_lt (Cost.rows_le h))) (cubic_record _)),
    fun q t e => record_inj b t e⟩

end Wiring.Phase.Guards.Front
