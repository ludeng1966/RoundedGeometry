import CriticalLayers.OptimalCodec

/-! Two equivalent worst-case recovery tasks. For the numerical one the
reader sees only a rational matrix, without a dimension, a field, the
input boxes or the pins. Its lower bounds already hold on Roof.make. -/
open Lean.Grind Std RN Unified
namespace CriticalLayers
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
open Station
namespace FiltrationCode
variable {n q : Nat}

theorem off_exact_all (complete : CompleteD K) :
    Recovery K n q false ↔ bell n ≤ q := by
  refine ⟨?_,off_upper⟩
  rintro ⟨read,ok⟩
  obtain ⟨c,f⟩ := Roof.global_field complete n
  let p := fun i => embedPointD (K:=K) (Roof.pins n i)
  let z := fun a : Partition n => ((a,fun _ => false) : Token n)
  have get (a) := ok _ p c (Roof.make (z a)).Region (f (Roof.perm (z a)))
  let m := fun a => Classical.choose (get a)
  apply size_bound (catalog n) m
  intro a b e
  apply Partition.ext
  intro i j
  by_cases ne : i=j
  · subst j
    exact iff_of_true (a.laws.refl i) (b.laws.refl i)
  let r : Radius K := ⟨5/2,by grind⟩
  have w (u) : read _ p c (m u) r i j ↔ u.rel i j := by
    refine Iff.trans (Classical.choose_spec (get u) r i j (.inr ne)) ?_
    refine Iff.trans (Roof.matrix complete (z u) i j r.property) ?_
    simp [Roof.truth,r,ne,z]
    grind
  rw [← w a,← w b,e]

namespace Solver

def TableRecovery (n q : Nat) (all : Bool) :=
  ∃ f : Heights n → Fin q → Table n,
    ∀ d, 0 < d → ∀ (P : Program d) (pins : Fin n → VecD Rat d),
      let T := answers P pins
      ∃ m, ∀ i j, (all = true ∨ i ≠ j) → f (heights T) m i j = T i j

noncomputable def alphabetSize (n : Nat) (all : Bool) :=
  if all then bell n * 2^n else bell n

theorem table_upper (complete : CompleteD K) (all : Bool) (h : alphabetSize n all ≤ q) :
    TableRecovery n q all := by
  refine ⟨fun H m => if all then read H m.val else readOff H m.val,?_⟩
  intro d dim P pins
  obtain ⟨c,f⟩ := field_exists complete dim (program_bound P)
  obtain ⟨bound,full,off,yes⟩ := transport complete dim P P pins f f
  cases all with
  | false =>
    exact ⟨⟨_,Nat.lt_of_lt_of_le bound h⟩,fun i j ne => off i j (by grind)⟩
  | true =>
    exact ⟨⟨_,Nat.lt_of_lt_of_le full h⟩,fun i j _ => congrFun (congrFun yes i) j⟩

noncomputable def roofTable (a : Token n) := answers (Roof.make a) (Roof.pins n)

def fixedHeights (n : Nat) : Heights n := fun i j => if i=j then 3 else 5/2

theorem fixed_heights (complete : CompleteD K) (a : Token n) :
    heights (roofTable a) = fixedHeights n := by
  classical
  funext i j
  unfold heights roofTable answers fixedHeights
  rw [Roof.solve complete]
  split <;> rfl

theorem roof_labels (complete : CompleteD K) {a b : Token n}
    (eq : ∀ i j, i ≠ j → roofTable a i j = roofTable b i j) : a.1 = b.1 := by
  classical
  apply Partition.ext
  intro i j
  by_cases ne : i=j
  · subst j; exact iff_of_true (a.1.laws.refl i) (b.1.laws.refl i)
  have e := congrArg hit (eq i j ne)
  simp only [roofTable,answers,Roof.solve complete,ite_eq_right ne,hit] at e
  exact decide_eq_true_iff.symm.trans (e ▸ decide_eq_true_iff)

theorem roof_bits (complete : CompleteD K) {a b : Token n}
    (eq : ∀ i, roofTable a i i = roofTable b i i) : a.2 = b.2 := by
  classical
  funext i
  have e := congrArg hit (eq i)
  simpa only [roofTable,answers,Roof.solve complete,ite_true,hit] using e

theorem table_lower (complete : CompleteD K) (all : Bool)
    (h : TableRecovery n q all) : alphabetSize n all ≤ q := by
  obtain ⟨g,ok⟩ := h
  have get (a : Token n) := ok _ (by omega) (Roof.make a) (Roof.pins n)
  let m := fun a => Classical.choose (get a)
  have w (a : Token n) (i j : Fin n) (c : all = true ∨ i ≠ j) :
      g (fixedHeights n) (m a) i j = roofTable a i j := by
    rw [← fixed_heights complete a]
    exact Classical.choose_spec (get a) i j c
  cases all with
  | false =>
    let z := fun a : Partition n => ((a,fun _ => false) : Token n)
    apply size_bound (catalog n) (fun a => m (z a))
    intro a b e
    apply roof_labels (a:=z a) (b:=z b) complete
    intro i j ne
    rw [← w (z a) i j (.inr ne),← w (z b) i j (.inr ne),e]
  | true =>
    apply size_bound (tokens n) m
    intro a b e
    have same (i j) : roofTable a i j = roofTable b i j := by
      rw [← w a i j (.inl rfl),← w b i j (.inl rfl),e]
    exact Prod.ext (roof_labels complete (fun i j _ => same i j))
      (roof_bits complete (fun i => same i i))

theorem table_exact (complete : CompleteD K) (all : Bool) :
    TableRecovery n q all ↔ alphabetSize n all ≤ q :=
  ⟨table_lower complete all,table_upper complete all⟩

theorem same_cost (complete : CompleteD K) (all : Bool) :
    Recovery K n q all ↔ TableRecovery n q all := by
  rw [table_exact complete]
  cases all
  · exact off_exact_all complete
  · exact full_exact complete

theorem widths (complete : CompleteD K) (n k : Nat) :
    (TableRecovery n (2^k) false ↔ offWidth n ≤ k) ∧
    (TableRecovery n (2^k) true ↔ fullWidth n ≤ k) :=
  ⟨(table_exact complete false).trans (off_width n k).symm,
    (table_exact complete true).trans (full_width n k).symm⟩

end Solver
end FiltrationCode
end CriticalLayers
