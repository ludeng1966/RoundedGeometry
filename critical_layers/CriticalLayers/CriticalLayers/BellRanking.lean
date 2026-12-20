import CriticalLayers.BellRecursion
import CriticalLayers.MessageCount

/-! Exact Bell numbering. Distinct ordinals are distinct partitions.
Rank and unrank operate on natural numbers and finite arrays only. -/
open Lean.Grind Std RN Unified
namespace CriticalLayers.FiltrationCode
open Station
namespace Numbering
variable {n k t : Nat}

def index (a : Fin n → Fin n) := number 0 (colours a)

def labels (n t : Nat) (i : Fin n) :=
  Solver.least i (fun j => decide (stringOf n 0 t i = stringOf n 0 t j))

theorem labels_eq (n t : Nat) :
    labels n t = first (Partition.ofMap (stringOf n 0 t)) :=
  funext fun i => Solver.least_eq _ i _ (fun _ => decide_eq_true_iff)

theorem labels_index (P : Partition n) : labels n (index (first P)) = first P := by
  rw [labels_eq,index,read_number (colours_growth P)]
  have e : Partition.ofMap (colours (first P)) = P := Partition.ext (colours_iff P)
  rw [e]

theorem index_labels (l : t < count n 0) : index (labels n t) = t := by
  obtain ⟨g,e⟩ := write_number n 0 t l
  rw [labels_eq,index,renumber g,e]

theorem count_bell (n : Nat) : count n 0 = bell n := by
  classical
  apply Nat.le_antisymm
  · let f := fun i : Fin (count n 0) => Partition.ofMap (stringOf n 0 i.val)
    apply size_bound (Deck.fin (count n 0)) (fun i => (catalog n).encode (f i))
    intro i j h
    have e := (catalog n).inj h
    have eql : labels n i.val = labels n j.val := by
      rw [labels_eq,labels_eq]
      exact congrArg first e
    apply Fin.ext
    exact (index_labels i.isLt).symm.trans
      ((congrArg index eql).trans (index_labels j.isLt))
  let f := fun P : Partition n =>
    (⟨index (first P),number_bound (colours_growth P)⟩ : Fin (count n 0))
  apply size_bound (catalog n) f
  intro P Q eq
  have h : index (first P) = index (first Q) := congrArg Fin.val eq
  have e : first P = first Q := by rw [← labels_index P,h,labels_index]
  apply Partition.ext
  intro i j
  rw [← Solver.first_iff,← Solver.first_iff,e]

theorem bell_algorithm (n : Nat) : ways n 0 = bell n := (ways_eq n 0).trans (count_bell n)

theorem index_lt_bell (P : Partition n) : index (first P) < bell n := by
  rw [← count_bell]
  exact number_bound (colours_growth P)

def flagsNumber : {n : Nat} → (Fin n → Bool) → Nat
  | 0, _ => 0
  | _+1, b => 2 * flagsNumber (fun i => b i.succ) + (if b 0 then 1 else 0)

theorem flags_bound (b : Fin n → Bool) : flagsNumber b < 2^n := by
  induction n with
  | zero => simp [flagsNumber]
  | succ n ih =>
    have := ih (fun i => b i.succ)
    rw [Nat.pow_succ,flagsNumber]
    split <;> omega

theorem flags_read (b : Fin n → Bool) (i : Fin n) : (flagsNumber b).testBit i.val = b i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero =>
      change (flagsNumber b).testBit 0 = _
      rw [flagsNumber,Nat.testBit_zero,Nat.mul_add_mod]
      cases e : b 0 <;> simp
    | succ i =>
      change (flagsNumber b).testBit (i.val+1) = _
      rw [flagsNumber,Nat.testBit_add_one,Nat.mul_add_div (by decide : 0 < 2)]
      have e : (if b 0 then 1 else 0) / 2 = 0 := by split <;> decide
      rw [e]
      exact ih (fun j => b j.succ) i

def serial (m : Solver.Packet n) := 2^n * index m.labels + flagsNumber m.flags

def prepend (x : Nat) (xs : Vector Nat n) : Vector Nat (n+1) :=
  Vector.ofFn (cons x (fun i => xs[i.val]))

/-- Compute the whole restricted growth string in one descent. -/
def digits : (n : Nat) → Nat → Nat → Vector Nat n
  | 0, _, _ => Vector.ofFn Fin.elim0
  | n+1, k, t =>
    let s := ways n k
    if t < k*s then prepend (t/s) (digits n k (t%s))
    else prepend k (digits n (k+1) (t-k*s))

theorem digits_correct (n k t : Nat) (i : Fin n) : (digits n k t)[i.val] = stringOf n k t i := by
  induction n generalizing k t with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [digits,stringOf]
    dsimp only
    split <;> simp only [prepend,Vector.getElem_ofFn,ih]
    <;> rfl

/-- Share the unranked string and the list of least representatives. -/
def labelData (n t : Nat) : Vector (Fin n) n :=
  let codes := digits n 0 t
  Vector.ofFn (fun i => Solver.least i (fun j => decide (codes[i.val] = codes[j.val])))

def lookupNames (xs : Vector (Fin n) n) (i : Fin n) := xs[i.val]

theorem lookup_correct (n t : Nat) : lookupNames (labelData n t) = labels n t := by
  funext i
  simp [lookupNames,labelData,labels,digits_correct]
  <;> rfl

def packet (n t : Nat) : Solver.Packet n :=
  ⟨lookupNames (labelData n (t / 2^n)),fun i => t.testBit i.val⟩

theorem serial_bound (m : Solver.Packet n) (P : Partition n) (h : m.labels = first P) :
    serial m < bell n * 2^n := by
  apply (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide : 0 < 2))).mp
  rw [serial,Nat.mul_add_div (Nat.pow_pos (by decide : 0 < 2)),
    Nat.div_eq_of_lt (flags_bound _),h]
  exact index_lt_bell P

theorem packet_serial (m : Solver.Packet n) (P : Partition n) (h : m.labels = first P) :
    packet n (serial m) = m := by
  have a : serial m / 2^n = index (first P) := by
    rw [serial,Nat.mul_add_div (Nat.pow_pos (by decide : 0 < 2)),
      Nat.div_eq_of_lt (flags_bound _),h,Nat.add_zero]
  have b : (fun i : Fin n => (serial m).testBit i.val) = m.flags := by
    funext i
    have eq : serial m % 2^n = flagsNumber m.flags := by
      rw [serial,Nat.mul_add_mod,Nat.mod_eq_of_lt (flags_bound _)]
    have v := Nat.testBit_mod_two_pow (serial m) n i.val
    rw [eq,flags_read,decide_eq_true i.isLt,Bool.true_and] at v
    exact v.symm
  rw [packet,lookup_correct,a,labels_index,← h,b]

end Numbering
end CriticalLayers.FiltrationCode
