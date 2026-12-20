import CriticalLayers.FiniteCorrect

/-! Restricted growth strings in order of first occurrence.
No numbering of the blocks is part of the input partition. -/
open Lean.Grind Std RN Unified
namespace CriticalLayers.FiltrationCode
open Station
namespace Numbering
variable {n k t : Nat}

/-- At most the k old colours may be used without an earlier occurrence. -/
def Growth (k : Nat) (f : Fin n → Nat) :=
  ∀ i j, k ≤ j → j < f i → ∃ u, u < i ∧ f u = j

def tail (f : Fin (n+1) → Nat) (i : Fin n) := f i.succ

def cons (a : Nat) (f : Fin n → Nat) (i : Fin (n+1)) :=
  Fin.cases (motive:=fun _ => Nat) a f i

theorem growth_cons (f : Fin (n+1) → Nat) (k : Nat) :
    Growth k f ↔ f 0 ≤ k ∧ Growth (if f 0 = k then k+1 else k) (tail f) := by
  constructor
  · intro h
    have le : f 0 ≤ k := by
      by_cases ok : f 0 ≤ k
      · exact ok
      obtain ⟨i,l,_⟩ := h 0 k (by omega) (by omega)
      change i.val < 0 at l
      omega
    refine ⟨le,?_⟩
    intro i j hj lt
    have high : f 0 < j := by split at hj <;> omega
    obtain ⟨v,l,e⟩ := h i.succ j (by split at hj <;> omega) lt
    cases v using Fin.cases with
    | zero => omega
    | succ v => exact ⟨v,Fin.succ_lt_succ_iff.mp l,e⟩
  rintro ⟨le,h⟩ i j old lt
  cases i using Fin.cases with
  | zero => omega
  | succ i =>
    by_cases same : f 0 = j
    · exact ⟨0,by change 0 < i.val+1; omega,same⟩
    obtain ⟨v,l,e⟩ := h i j (by split <;> omega) lt
    exact ⟨v.succ,Fin.succ_lt_succ_iff.mpr l,e⟩

theorem cons_growth {a : Nat} {f : Fin n → Nat} (l : a ≤ k)
    (h : Growth (if a=k then k+1 else k) f) : Growth k (cons a f) :=
  (growth_cons _ k).mpr ⟨l,h⟩

theorem growth_unique {f g : Fin n → Nat} (hf : Growth 0 f) (hg : Growth 0 g)
    (same : ∀ i j, f i = f j ↔ g i = g j) : f=g := by
  have step (k : Nat) : ∀ i : Fin n, i.val < k → f i = g i := by
    induction k with
    | zero => intro i h; omega
    | succ k ih =>
      intro i hi
      by_cases a : f i < g i
      · obtain ⟨v,lt,e⟩ := hg i (f i) (by omega) a
        have p := ih v (by omega)
        have := (same v i).mp (p.trans e)
        omega
      by_cases b : g i < f i
      · obtain ⟨v,lt,e⟩ := hf i (g i) (by omega) b
        have p := ih v (by omega)
        have := (same v i).mpr (p.symm.trans e)
        omega
      omega
  exact funext fun i => step n i i.isLt

def leaders (a : Fin n → Fin n) :=
  (List.finRange n).filter (fun i => decide (a i = i))

def colours (a : Fin n → Fin n) (i : Fin n) := (leaders a).idxOf (a i)

theorem leader (P : Partition n) (i : Fin n) :
    i ∈ leaders (first P) ↔ first P i = i := by simp [leaders]

theorem fixed (P : Partition n) (i : Fin n) : first P (first P i) = first P i :=
  (Solver.first_iff P _ _).mpr (P.laws.symm (first_mem _ _))

theorem index_lt (P : Partition n) (i : Fin n) :
    (leaders (first P)).idxOf (first P i) < (leaders (first P)).length :=
  List.idxOf_lt_length_iff.mpr ((leader _ _).mpr (fixed P i))

theorem colours_iff (P : Partition n) (i j) :
    colours (first P) i = colours (first P) j ↔ P.rel i j := by
  rw [← Solver.first_iff P i j]
  unfold colours
  refine ⟨?_,fun e => by rw [e]⟩
  intro e
  have same := congrArg (leaders (first P)).get
    (show (⟨_,index_lt P i⟩ : Fin _) = ⟨_,index_lt P j⟩ from Fin.ext e)
  exact (List.getElem_idxOf (index_lt P i)).symm.trans
    (same.trans (List.getElem_idxOf (index_lt P j)))

theorem colours_growth (P : Partition n) : Growth 0 (colours (first P)) := by
  intro i j _ lt
  let xs := leaders (first P)
  have bound := index_lt P i
  have hj : j < xs.length := Nat.lt_trans lt bound
  have increasing : xs.Pairwise (fun x y => x < y) :=
    (List.pairwise_lt_finRange _).filter _
  have unique : xs.Nodup := List.filter_sublist.nodup (List.nodup_finRange _)
  have e : first P xs[j] = xs[j] := (leader P _).mp (List.getElem_mem _)
  have hi : xs[j] < first P i := by
    have m := List.pairwise_iff_getElem.mp increasing j _ hj bound lt
    rwa [List.getElem_idxOf] at m
  have low := first_le P (P.laws.refl i)
  refine ⟨xs[j],by omega,?_⟩
  unfold colours
  rw [e]
  exact unique.idxOf_getElem _ hj

theorem renumber {g : Fin n → Nat} (h : Growth 0 g) :
    colours (first (Partition.ofMap g)) = g :=
  growth_unique (colours_growth _) h (colours_iff _)

end Numbering
end CriticalLayers.FiltrationCode
