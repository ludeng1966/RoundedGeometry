import CriticalLayers.LocalFactor

/-! A fixed numerical height matrix must have transitive weak cuts.
Conversely all closed endpoints work for every matrix with this property. -/
open Lean.Grind Std RN
namespace CriticalLayers.Profile
open Station FiltrationCode
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
variable {n : Nat} {H : Matrix K n} {B : Bits n} {i j k : Fin n} {r : K} {full : Bool}


structure Good (H : Matrix K n) : Prop where
  nonneg : ∀ i j, 0 ≤ H i j
  symm : ∀ i j, H i j = H j i
  triangle : ∀ i j k, H i j ≤ H i k ∨ H j k ≤ H i k

namespace Good

theorem exists_bits (nonneg : ∀ i j, 0 ≤ H i j) : (∃ B, Coherent H B) ↔ Good H := by
  constructor
  · rintro ⟨B,w⟩
    obtain ⟨rev,tr⟩ := (tests_iff nonneg).mpr w
    refine ⟨nonneg,?_,?_⟩
    · intro i j
      have a := rev i j
      have b := rev j i
      unfold below at *
      grind
    intro i j k
    have := tr i j k
    unfold below at *
    grind
  intro g
  refine ⟨fun _ _ => true,(tests_iff nonneg).mp ?_⟩
  refine ⟨fun i j => .inr ⟨g.symm i j,id⟩,?_⟩
  intro i j k
  have := g.triangle i j k
  unfold below
  grind

omit [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] in
theorem diagonal (g : Good H) (i j) : H i j ≤ H i i := by
  have := g.triangle i j i
  have := g.symm i j
  grind

theorem step (g : Good H) (a : r ≤ H i j) (b : r ≤ H j k) : r ≤ H i k := by
  have := g.triangle i j k
  grind

theorem step_lt (g : Good H) (a : r < H i j) (b : r < H j k) : r < H i k := by
  have := g.triangle i j k
  grind

def weak (g : Good H) (r : K) : Partition n where
  rel i j := i=j ∨ r ≤ H i j
  laws := by
    refine ⟨fun i => .inl rfl,?_,?_⟩
    · intro i j h; rw [g.symm]; exact h.imp_left Eq.symm
    rintro i j k (rfl|l) m
    · exact m
    rcases m with rfl | k
    · exact .inr l
    exact .inr (g.step l k)

def strict (g : Good H) (r : K) : Partition n where
  rel i j := i=j ∨ r < H i j
  laws := by
    refine ⟨fun i => .inl rfl,?_,?_⟩
    · intro i j h; rw [g.symm]; exact h.imp_left Eq.symm
    rintro i j k (rfl|l) m
    · exact m
    rcases m with rfl | k
    · exact .inr l
    exact .inr (g.step_lt l k)

end Good

variable [DecidableLE K] [DecidableLT K]

def parent (H : Matrix K n) (r : K) (i : Fin n) :=
  Solver.least i (fun j => decide (i=j ∨ r ≤ H i j))

def leaderAt (H : Matrix K n) (r : K) (i : Fin n) :=
  Solver.least i (fun j => decide (i=j ∨ r < H i j))

omit [DecidableLT K] in
theorem Good.parent_eq (g : Good H) (r : K) (i : Fin n) :
    parent H r i = first (g.weak r) i :=
  Solver.least_eq _ i _ (fun _ => decide_eq_true_iff)

omit [DecidableLE K] in
theorem Good.leader_eq (g : Good H) (r : K) (i : Fin n) :
    leaderAt H r i = first (g.strict r) i :=
  Solver.least_eq _ i _ (fun _ => decide_eq_true_iff)

omit [DecidableLT K] in
theorem Good.parents (g : Good H) (r : K) (i j : Fin n) :
    parent H r i = parent H r j ↔ i=j ∨ r ≤ H i j := by
  rw [g.parent_eq,g.parent_eq,Solver.first_iff]
  rfl

omit [DecidableLE K] in
theorem Good.leaders (g : Good H) (r : K) (i j : Fin n) :
    leaderAt H r i = leaderAt H r j ↔ i=j ∨ r < H i j := by
  rw [g.leader_eq,g.leader_eq,Solver.first_iff]
  rfl

omit [DecidableLE K] in
theorem Good.own (g : Good H) (r : K) (i : Fin n) :
    i = leaderAt H r i ∨ r < H i (leaderAt H r i) := by
  rw [g.leader_eq]
  exact first_mem (g.strict r) i

omit [DecidableLE K] in
theorem Good.fixed (g : Good H) (r : K) (i : Fin n) :
    leaderAt H r (leaderAt H r i) = leaderAt H r i :=
  ((g.leaders r _ _).mpr (g.own r i)).symm

theorem Good.same_parent (g : Good H) (r : K) (i : Fin n) :
    parent H r (leaderAt H r i) = parent H r i := by
  symm
  exact (g.parents r _ _).mpr ((g.own r i).imp_right (fun _ => by grind))

omit [DecidableLE K] in
theorem Good.above (g : Good H) (h : r ≤ H i i) :
    r ≤ H (leaderAt H r i) (leaderAt H r i) := by
  rcases g.own r i with e|l
  · rwa [← e]
  have := g.symm i (leaderAt H r i)
  have := g.diagonal (leaderAt H r i) i
  grind

end CriticalLayers.Profile
