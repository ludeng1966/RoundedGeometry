import CriticalLayers.BellRanking
import CriticalLayers.TwoEvents

/-! An exact integer payload and two working decoders. The real input
is the matrix of solver reports. The side information consists of
numeric heights only, using 0 also for a missing route. -/
open Lean.Grind Std RN Unified
namespace CriticalLayers
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
variable {d : Nat}
open Unified.Filtration
variable {S T U : VecD K d → Prop} {W : CutsD K d} {p q x y : VecD K d}
variable {a b r s t u v e : K} {c : VecD K d → K}
open Station
namespace FiltrationCode
namespace Solver
variable {n : Nat} {i j k : Fin n}

open Numbering

def width (m : Nat) := if m ≤ 1 then 0 else (m-1).log2 + 1

theorem width_iff (m k : Nat) : width m ≤ k ↔ m ≤ 2^k := by
  unfold width
  split
  · have := Nat.pow_pos (n:=k) (by decide : 0 < 2)
    omega
  next no =>
    have := Nat.log2_lt (n:=m-1) (k:=k) (by omega)
    omega

def offWidth (n : Nat) := width (ways n 0)
def fullWidth (n : Nat) := offWidth n + n

theorem off_width (n k : Nat) : offWidth n ≤ k ↔ bell n ≤ 2^k := by
  rw [offWidth,bell_algorithm,width_iff]

theorem full_width (n k : Nat) : fullWidth n ≤ k ↔ bell n * 2^n ≤ 2^k := by
  constructor
  · intro h
    have a := (off_width n (offWidth n)).mp (Nat.le_refl _)
    have w := Nat.mul_le_mul_right (2^n) a
    rw [← Nat.pow_add] at w
    exact Nat.le_trans w (Nat.pow_le_pow_right (by decide : 0 < 2) h)
  intro l
  have pos : 0 < bell n := by rw [← count_bell]; exact positive _ _
  have p : 0 < 2^n := Nat.pow_pos (by decide)
  have h : n ≤ k := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    (Nat.le_trans (Nat.le_mul_of_pos_left _ pos) l)
  have y := show 2^k = 2^(k-n) * 2^n by rw [← Nat.pow_add,Nat.sub_add_cancel h]
  rw [y] at l
  have bound : bell n ≤ 2^(k-n) := by
    by_cases w : bell n ≤ 2^(k-n)
    · exact w
    have := Nat.mul_lt_mul_of_pos_right (by omega : 2^(k-n) < bell n) p
    omega
  have := (off_width n (k-n)).mpr bound
  unfold fullWidth
  omega

theorem minimal (complete : CompleteD K) (n : Nat) (hn : 2 ≤ n) (k : Nat) :
    (Recovery K n (2^k) false ↔ offWidth n ≤ k) ∧
    (Recovery K n (2^k) true ↔ fullWidth n ≤ k) :=
  ⟨(off_exact complete hn).trans (off_width n k).symm,
    (full_exact complete).trans (full_width n k).symm⟩

def sendOff (T : Table n) := index (encode T).labels
def send (T : Table n) := serial (encode T)
def packetOff (n t : Nat) : Packet n := ⟨lookupNames (labelData n t),fun _ => false⟩
def readOff (H : Heights n) (t : Nat) : Table n := decode H (packetOff n t)
def read (H : Heights n) (t : Nat) : Table n := decode H (packet n t)

theorem transport (complete : CompleteD K) (dim : 0 < d)
    (P Q : Program d) (pins : Fin n → VecD Rat d)
    (f : FieldOf P.Region c) (g : FieldOf Q.Region c) :
    let T := answers Q pins
    let H := heights (answers P pins)
    sendOff T < bell n ∧ send T < bell n * 2^n ∧
    (∀ i j, i ≠ j → readOff H (sendOff T) i j = T i j) ∧
    read H (send T) = T := by
  let T := answers Q pins
  let H := heights (answers P pins)
  let ps := fun i => embedPointD (K:=K) (pins i)
  let A := message ps c Q.Region
  have ok : Exact Q.Region ps T := fun i j => Q.correct complete dim _ _
  have names : (encode T).labels = first A := canonical complete g ok
  have change : decode H (encode T) = T := interchange complete dim P Q pins f g
  refine ⟨?_,serial_bound (encode T) A names,?_,?_⟩
  · change index (encode T).labels < _
    rw [names]
    exact index_lt_bell A
  · intro i j ne
    change readOff H (sendOff T) i j = T i j
    have e : labels n (sendOff T) = (encode T).labels := by rw [sendOff,names,labels_index]
    apply Eq.trans _ (congrFun (congrFun change i) j)
    simp only [readOff,packetOff,decode,bit,ite_eq_right ne,lookup_correct,e]
  change read H (send T) = T
  rw [read,send,packet_serial _ A names,change]

theorem solver_codec (complete : CompleteD K) (dim : 0 < d)
    (P : Program d) (pins : Fin n → VecD Rat d) :
    let T := answers P pins
    sendOff T < 2^(offWidth n) ∧ send T < 2^(fullWidth n) ∧
    (∀ i j, i ≠ j → readOff (heights T) (sendOff T) i j = T i j) ∧
    read (heights T) (send T) = T := by
  obtain ⟨c,f⟩ := field_exists complete dim (program_bound P)
  obtain ⟨a,b,h⟩ := transport complete dim P P pins f f
  exact ⟨Nat.lt_of_lt_of_le a ((off_width n _).mp (Nat.le_refl _)),
    Nat.lt_of_lt_of_le b ((full_width n _).mp (Nat.le_refl _)),h⟩

end Solver
end FiltrationCode
end CriticalLayers
