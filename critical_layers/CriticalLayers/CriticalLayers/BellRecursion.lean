import CriticalLayers.GrowthStrings

/-! Exact dynamic programming for block counts. The recurrence is
used for proofs. Executables evaluate a triangular array of counts. -/
open Lean.Grind Std RN Unified
namespace CriticalLayers.FiltrationCode
open Station
namespace Numbering
variable {n k t : Nat}

def count : Nat → Nat → Nat
  | 0, _ => 1
  | n+1, k => k * count n k + count n (k+1)

theorem positive (n k : Nat) : 0 < count n k := by
  induction n generalizing k with
  | zero => simp [count]
  | succ n ih => rw [count]; have := ih (k+1); omega

def row : Nat → Nat → Array Nat
  | 0, width => Array.ofFn (fun _ : Fin width => 1)
  | n+1, width =>
    let u := row n (width+1)
    Array.ofFn (fun i : Fin width =>
      i.val * (u[i.val]?).getD 0 + (u[i.val+1]?).getD 0)

theorem row_correct (n width k : Nat) (h : k < width) :
    ((row n width)[k]?).getD 0 = count n k := by
  have at_index {width k : Nat} (h : k < width) (f : Fin width → Nat) : ((Array.ofFn f)[k]?).getD 0 = f ⟨k,h⟩ := by
    have lt : k < (Array.ofFn f).size := by rwa [Array.size_ofFn]
    rw [Array.getElem?_eq_getElem lt,Array.getElem_ofFn]
    rfl
  induction n generalizing width k with
  | zero => rw [row,count]; exact at_index h _
  | succ n ih =>
    rw [row,count]
    dsimp only
    rw [at_index h]
    dsimp only
    rw [ih _ _ (by omega),ih _ _ (by omega)]

def ways (n k : Nat) := ((row n (k+1))[k]?).getD 0

theorem ways_eq (n k : Nat) : ways n k = count n k :=
  row_correct _ _ _ (by omega)

def number : {n : Nat} → Nat → (Fin n → Nat) → Nat
  | 0, _, _ => 0
  | n+1, k, x =>
    x 0 * ways n k + number (if x 0 = k then k+1 else k) (tail x)

def stringOf : (n : Nat) → Nat → Nat → Fin n → Nat
  | 0, _, _ => Fin.elim0
  | n+1, k, t =>
    let s := ways n k
    if t < k*s then cons (t/s) (stringOf n k (t%s))
    else cons k (stringOf n (k+1) (t-k*s))

theorem small_index (i : Nat) (left : i < k) (rest : t < count n k) :
    i * count n k + t < k * count n k := by
  have w := Nat.mul_le_mul_right (count n k) (show i+1 ≤ k by omega)
  rw [Nat.succ_mul] at w
  omega

theorem number_bound {f : Fin n → Nat} (h : Growth k f) : number k f < count n k := by
  induction n generalizing k with
  | zero => simp [number,count]
  | succ n ih =>
    obtain ⟨low,ok⟩ := (growth_cons _ _).mp h
    rw [number,count,ways_eq]
    by_cases eq : f 0 = k
    · rw [ite_eq_left eq] at ok ⊢
      have := ih ok
      rw [eq]
      omega
    rw [ite_eq_right eq] at ok ⊢
    have := small_index (f 0) (k:=k) (by omega) (ih ok)
    omega

theorem cons_tail (f : Fin (n+1) → Nat) : cons (f 0) (tail f) = f := by
  funext i
  cases i using Fin.cases <;> rfl

theorem read_number {f : Fin n → Nat} (h : Growth k f) :
    stringOf n k (number k f) = f := by
  induction n generalizing k with
  | zero => funext i; exact Fin.elim0 i
  | succ n ih =>
    obtain ⟨low,ok⟩ := (growth_cons _ _).mp h
    rw [number,stringOf,ways_eq]
    dsimp only
    by_cases eq : f 0 = k
    · rw [ite_eq_left eq] at ok ⊢
      rw [eq,ite_eq_right (by omega),Nat.add_sub_cancel_left,ih ok,← eq]
      exact cons_tail _
    rw [ite_eq_right eq] at ok ⊢
    have bound := number_bound ok
    have small := small_index (f 0) (k:=k) (by omega) bound
    rw [ite_eq_left small,Nat.mul_comm (f 0),Nat.mul_add_div (positive n k),
      Nat.div_eq_of_lt bound,Nat.add_zero (f 0),Nat.mul_add_mod,Nat.mod_eq_of_lt bound,ih ok]
    exact cons_tail _

theorem write_number (n k t : Nat) (l : t < count n k) :
    Growth k (stringOf n k t) ∧ number k (stringOf n k t) = t := by
  induction n generalizing k t with
  | zero =>
    rw [count] at l
    exact ⟨fun i => Fin.elim0 i,by rw [number]; omega⟩
  | succ n ih =>
    rw [count] at l
    rw [stringOf,ways_eq]
    dsimp only
    split
    · next below =>
      have low := (Nat.div_lt_iff_lt_mul (positive n k)).mpr below
      obtain ⟨valid,e⟩ := ih k (t%count n k) (Nat.mod_lt _ (positive n k))
      refine ⟨cons_growth (by omega) (by rw [ite_eq_right (by omega)]; exact valid),?_⟩
      rw [number,ways_eq]
      change t / count n k * count n k +
        number (if t / count n k = k then k+1 else k) (stringOf n k (t%count n k)) = t
      rw [ite_eq_right (by omega),e,Nat.mul_comm,Nat.div_add_mod]
    next high =>
      obtain ⟨valid,e⟩ := ih (k+1) (t-k*count n k) (by omega)
      refine ⟨cons_growth (by omega) (by simpa using valid),?_⟩
      rw [number,ways_eq]
      change k * count n k +
        number (if k=k then k+1 else k) (stringOf n (k+1) (t-k*count n k)) = t
      rw [ite_eq_left rfl,e]
      omega

end Numbering
end CriticalLayers.FiltrationCode
