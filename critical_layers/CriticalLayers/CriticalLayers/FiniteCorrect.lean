import CriticalLayers.FiniteCode

/-! Correctness of the finite algorithm, including unboundedly many
real queries and both possibilities at a zero numerical height. -/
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

variable {pins : Fin n → VecD K d} {T₀ : Table n}

def Exact (S : VecD K d → Prop) (pins : Fin n → VecD K d) (T₀ : Table n) :=
  ∀ i j, AnswerSpecD S (pins i) (pins j) (T₀ i j)

theorem first_iff (P : Partition n) (i j : Fin n) :
    first P i = first P j ↔ P.rel i j := by
  constructor
  · intro e
    have m := first_mem P i
    rw [e] at m
    exact P.laws.trans m (P.laws.symm (first_mem P j))
  intro h
  exact Fin.le_antisymm (first_le P (P.laws.trans h (first_mem P j)))
    (first_le P (P.laws.trans (P.laws.symm h) (first_mem P i)))

theorem child_eq (complete : CompleteD K) (f : FieldOf S c)
    (ok : Exact S pins T₀) {u : Rat} (t : Radius K) (atU : t.val = ratLineD u) (i) :
    child (heights T₀) u i = first (above pins c t) i := by
  apply least_eq
  intro j
  rw [decide_eq_true_iff]
  change (i=j ∨ u < value (T₀ i j)) ↔ i=j ∨
    ArcD (fun x => t.val < c x) (pins i) (pins j)
  rw [above_iff complete f (ok i j) t.property,atU,rat_ltD]

theorem join_iff (complete : CompleteD K) (f : FieldOf S c)
    (ok : Exact S pins T₀) (i j) :
    joinLabels (links T₀) i = joinLabels (links T₀) j ↔
      (message pins c S).rel i j := by
  constructor
  · apply no_extra (message pins c S)
    intro a e
    obtain ⟨⟨i,j⟩,m,rfl⟩ := List.mem_map.mp e
    let t : Radius K := ⟨_,nonnegative (ok i j)⟩
    have mid : (level pins S t).rel i j :=
      .inr ((at_height (ok i j)).mp (List.mem_filter.mp m).2)
    have w := ((nested pins f).decode t i j).mpr mid
    unfold edge
    simp only
    rw [child_eq complete f ok t rfl,child_eq complete f ok t rfl]
    exact w.2
  let g := joinLabels (links T₀)
  have maps (t : Radius K) (i j) (m : (level pins S t).rel i j) :
      g (first (above pins c t) i) = g (first (above pins c t) j) := by
    rcases m with rfl | path
    · rfl
    have lim := upper (ok i j) t.property path
    by_cases l : t.val < ratLineD (value (T₀ i j))
    · have e : (above pins c t).rel i j := .inr ((above_iff complete f (ok i j) t.property).mpr l)
      rw [(first_iff _ i j).mpr e]
    have eq : t.val = ratLineD (value (T₀ i j)) := by grind
    have w : hit (T₀ i j) = true := (at_height (ok i j)).mpr (by rwa [← eq])
    rw [← child_eq complete f ok t eq,← child_eq complete f ok t eq]
    exact joins (event w)
  intro h
  have paint : ConstantOnEdges (above pins c) (level pins S) (fun z => g i = g z) :=
    fun t u v m => by simp only [maps t u v m]
  exact (h _ paint).mp rfl

theorem canonical (complete : CompleteD K) (f : FieldOf S c) (ok : Exact S pins T₀) :
    (encode T₀).labels = first (message pins c S) := by
  funext i
  apply least_eq
  exact fun j => decide_eq_true_iff.trans (join_iff complete f ok i j)

theorem bit_correct (complete : CompleteD K) (grid : OnGrid W S) (box : BoxBoundD S)
    (f : FieldOf S c) (ok : Exact S pins T₀) (i j) :
    bit (heights T₀) (encode T₀) i j = hit (T₀ i j) := by
  by_cases e : i=j
  · subst j; simp [bit,encode]
  let t : Radius K := ⟨_,nonnegative (ok i j)⟩
  have weak : (atLeast pins c t).rel i j := .inr (weak_height complete grid box f (ok i j))
  apply Bool.eq_iff_iff.mpr
  have eq : t.val = ratLineD (heights T₀ i j) := rfl
  rw [bit,ite_eq_right e,decide_eq_true_iff,canonical complete f ok,
    child_eq complete f ok t eq,child_eq complete f ok t eq,first_iff,at_height (ok i j)]
  exact (and_iff_right weak).symm.trans (off_diagonal f e t)

theorem roundtrip (complete : CompleteD K) (grid : OnGrid W S) (box : BoxBoundD S)
    (f : FieldOf S c) (ok : Exact S pins T₀) : decode (heights T₀) (encode T₀) = T₀ := by
  funext i j
  unfold decode
  rw [bit_correct complete grid box f ok]
  exact recover_answer (ok i j)

theorem program_roundtrip (complete : CompleteD K) (dim : 0 < d) (P : Program d)
    (pins : Fin n → VecD Rat d) :
    decode (heights (answers P pins)) (encode (answers P pins)) = answers P pins := by
  obtain ⟨c,f⟩ := field_exists complete dim (program_bound P)
  exact roundtrip complete (program_grid P) (program_bound P) f
    (pins:=fun i => embedPointD (pins i))
    (fun i j => P.correct complete dim (pins i) (pins j))

theorem interchange (complete : CompleteD K) (dim : 0 < d) (P Q : Program d)
    (pins : Fin n → VecD Rat d) (f : FieldOf P.Region c) (g : FieldOf Q.Region c) :
    decode (heights (answers P pins)) (encode (answers Q pins)) = answers Q pins := by
  rw [same_heights complete dim P Q pins f g,program_roundtrip complete dim]

end Solver
end FiltrationCode
end CriticalLayers
