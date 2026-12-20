import Unified.PromiseTape

/-! A uniform cutoff for the serialized machine. The list of possible
tapes exists in the proof only. The runner keeps a binary countdown,
one tape, and the read-only instance. -/
open Lean.Grind Std RN
namespace Unified
namespace Rails
namespace Endpoint
namespace Upper
open Wiring Bits
variable {I : Instance} {s : Stream} {i j u v d m n : Nat}

def tapes : Nat → List Stream
  | 0 => [[]]
  | k+1 => [] :: ((tapes k).map (false::·) ++ (tapes k).map (true::·))

theorem tape_mem {t : Stream} (h : t.length ≤ n) : t ∈ tapes n := by
  induction n generalizing t with
  | zero =>
    have : t = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp [this,tapes]
  | succ n ih =>
    cases t with
    | nil => simp [tapes]
    | cons b t =>
      have a := ih (t:=t) (by simp at h; exact h)
      cases b <;> simp [tapes,a]

theorem tape_count (n : Nat) : (tapes n).length + 1 = 2^(n+1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [tapes,List.length_cons,List.length_append,List.length_map,List.length_map,
      Nat.pow_succ,← ih]
    omega

theorem no_loop (x : Nat → Stream) (det : ∀ i j, x i=x j → x (i+1)=x (j+1))
    {z : Stream} (k : Nat) (stop : ∀ t, k ≤ t → x t=z) (neq : x 0 ≠ z) (m : Nat) :
    x (m+1) ≠ x 0 := by
  intro q
  have shift (t : Nat) : x (m+1+t) = x t := by
    induction t with
    | zero => exact q
    | succ t ih => exact det _ _ ih
  apply neq
  induction k with
  | zero => exact stop _ (by omega)
  | succ k ih =>
    exact ih (fun t h => (shift t).symm.trans (stop _ (by omega)))

theorem cutoff (n : Nat) (l : List Stream) (len : l.length ≤ n)
    (x : Nat → Stream) (mem : ∀ k, x k ∈ l)
    (det : ∀ i j, x i=x j → x (i+1)=x (j+1))
    {z : Stream} (endAt : ∃ k, ∀ t, k ≤ t → x t=z) : x n = z := by
  induction n generalizing l x with
  | zero =>
    have : l = [] := List.eq_nil_of_length_eq_zero (by omega)
    have := mem 0
    simp_all
  | succ n ih =>
    obtain ⟨k,stop⟩ := endAt
    by_cases eq : x 0=z
    · have step : x 1=z := (det 0 k (eq.trans (stop k (by omega)).symm)).trans
        (stop _ (by omega))
      have all (j : Nat) : x j=z := by
        induction j with
        | zero => exact eq
        | succ j h => exact (det j 0 (h.trans eq.symm)).trans step
      exact all _
    have size : (l.erase (x 0)).length ≤ n := by
      rw [List.length_erase_of_mem (mem 0)]; omega
    exact ih _ size (fun t => x (t+1))
      (fun t => (List.mem_erase_of_ne (no_loop x det k stop eq t)).mpr (mem _))
      (fun i j => det (i+1) (j+1)) ⟨k,fun t h => stop _ (by omega)⟩

def limit (n : Nat) := 2^(totalBudget n+1)

theorem at_limit (h : readBits3 s = some I) :
    atTime s (limit s.length) = tape (endState s.length (decideOne s)) := by
  refine cutoff _ (tapes (totalBudget s.length)) ?_ (atTime s)
    (fun k => tape_mem (memory h k)) ?_ (result_bits h)
  · rw [limit,← tape_count]; omega
  intro i j eq
  rw [atTime,atTime,eq]

def runFor (s : Stream) : Nat → Stream → Stream
  | 0, t => t
  | k+1, t => runFor s k (nextTape s t)

theorem run_eq (s : Stream) (n k : Nat) : runFor s n (atTime s k) = atTime s (k+n) := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    rw [runFor,← show atTime s (k+1) = nextTape s (atTime s k) from rfl,ih]
    congr 1
    omega

def clocked (s : Stream) : Bool :=
  if (readBits3 s).isSome then
    runFor s (limit s.length) (tape (beginState s.length)) == tape (endState s.length true)
  else false

theorem distinct (n : Nat) (x y : Bool) :
    tape (endState n x) = tape (endState n y) ↔ x=y := by
  constructor
  · intro e
    have a := congrArg untape e
    simp [roundtrip_tape,endState,inject] at a
    exact a
  exact fun h => by rw [h]

theorem clocked_eq (s : Stream) : clocked s = decideOne s := by
  cases h : readBits3 s with
  | none => simp [clocked,h,decideOne]
  | some I =>
    have r := run_eq s (limit s.length) 0
    rw [Nat.zero_add,at_limit h,atTime] at r
    apply Bool.eq_iff_iff.mpr
    simp [clocked,h,r,distinct]

theorem timer_size (n : Nat) {u : Nat} (g : u ≤ limit n) :
    (binary.put u).length ≤ 2*totalBudget n+5 := by
  have := counter_size (d:=totalBudget n+1) g
  omega

end Upper


end Endpoint
end Rails
end Unified
