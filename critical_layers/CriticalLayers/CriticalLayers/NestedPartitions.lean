import CriticalLayers.Partitions

/-! A simultaneous encoding lemma for nested equivalence relations.
One partition of the labels stores every middle level, even for an
infinite index type. The decoder needs only the two outside families. -/
open Lean.Grind Std RN Unified
namespace CriticalLayers
open Station
namespace FiltrationCode
variable {n : Nat} {i j k : Fin n}

theorem minimum (P : Partition n) (i : Fin n) :
    ∃ x, P.rel i x ∧ ∀ j, P.rel i j → x ≤ j := by
  classical
  let xs := (List.finRange n).filter (fun j => decide (P.rel i j))
  have mem (j) : j ∈ xs ↔ P.rel i j := by simp [xs]
  have hit := List.ne_nil_of_mem ((mem i).mpr (P.laws.refl i))
  exact ⟨xs.min hit,(mem _).mp (List.min_mem hit),fun _ h =>
    List.min_le_of_mem ((mem _).mpr h)⟩

noncomputable def first (P : Partition n) (i : Fin n) := Classical.choose (minimum P i)

theorem first_mem (P : Partition n) (i) : P.rel i (first P i) :=
  (Classical.choose_spec (minimum P i)).1

theorem first_le (P : Partition n) (m : P.rel i j) : first P i ≤ j :=
  (Classical.choose_spec (minimum P i)).2 _ m

def Refines (P Q : Partition n) := ∀ ⦃i j⦄, P.rel i j → Q.rel i j

/-- An outside class can attach to a coarser level at just its least label. -/
theorem single_attachment {P Q : Partition n} (sub : Refines P Q)
    (h : P.rel i (first Q j)) : first Q j = first P i := by
  refine Fin.le_antisymm (first_le Q ?_) (first_le P h)
  exact Q.laws.trans (first_mem Q j) (sub (P.laws.trans (P.laws.symm h) (first_mem P i)))

variable {T : Type} {strong middle weak : T → Partition n}

structure Nested (strong middle weak : T → Partition n) : Prop where
  lower : ∀ t, Refines (strong t) (middle t)
  upper : ∀ t, Refines (middle t) (weak t)
  order : ∀ r s, Refines (middle s) (middle r) ∨ Refines (weak r) (strong s)

def ConstantOnEdges (strong middle : T → Partition n) (paint : Fin n → Prop) :=
  ∀ t i j, (middle t).rel i j → (paint (first (strong t) i) ↔ paint (first (strong t) j))

/-- Equivalence closure of the edges between child representatives. -/
noncomputable def pack (strong middle : T → Partition n) : Partition n where
  rel i j := ∀ paint, ConstantOnEdges strong middle paint → (paint i ↔ paint j)
  laws := ⟨fun _ _ _ => Iff.rfl,fun h f m => (h f m).symm,
    fun h k f m => (h f m).trans (k f m)⟩

def unpack (strong weak : T → Partition n) (msg : Partition n) (r : T) (i j : Fin n) :=
  (weak r).rel i j ∧ msg.rel (first (strong r) i) (first (strong r) j)

open Classical in
noncomputable def foldOutside (P : Partition n) (i j : Fin n) :=
  if P.rel i j then j else first P i

theorem fold_inside {P : Partition n} (h : P.rel i j) : foldOutside P i j = j := by
  simp [foldOutside,h]

theorem fold_outer {P Q : Partition n} (sub : Refines P Q) (i j : Fin n) :
    foldOutside P i (first Q j) = first P i := by
  unfold foldOutside
  split
  · next h => exact single_attachment sub h
  · rfl

theorem fold_preserves {P Q : Partition n} (sub : Refines P Q) (i : Fin n)
    (h : P.rel j k) : P.rel (foldOutside Q i j) (foldOutside Q i k) := by
  have iff : Q.rel i j ↔ Q.rel i k :=
    ⟨fun m => Q.laws.trans m (sub h),fun m => Q.laws.trans m (Q.laws.symm (sub h))⟩
  by_cases m : Q.rel i j
  · rwa [fold_inside m,fold_inside (iff.mp m)]
  have no := fun v => m (iff.mpr v)
  simp only [foldOutside,ite_eq_right m,ite_eq_right no]
  exact P.laws.refl _

theorem Nested.edge (h : Nested strong middle weak) (r s : T)
    (i : Fin n) (e : (middle s).rel j k) :
    (middle r).rel (foldOutside (weak r) i (first (strong s) j))
      (foldOutside (weak r) i (first (strong s) k)) := by
  rcases h.order r s with fine|coarse
  · apply fold_preserves (h.upper r) i
    apply fine
    exact (middle s).laws.trans ((middle s).laws.symm (h.lower s (first_mem _ _)))
      ((middle s).laws.trans e (h.lower s (first_mem _ _)))
  rw [fold_outer coarse,fold_outer coarse]
  exact (middle r).laws.refl _

theorem Nested.decode (h : Nested strong middle weak) (r : T) (i j : Fin n) :
    unpack strong weak (pack strong middle) r i j ↔ (middle r).rel i j := by
  refine ⟨?_,fun m => ⟨h.upper r m,fun f w => w r i j m⟩⟩
  rintro ⟨same,code⟩
  let paint := fun k => (middle r).rel i (foldOutside (weak r) i k)
  have good : ConstantOnEdges strong middle paint := by
    intro s x y m
    have e := h.edge r s i m
    exact ⟨fun w => (middle r).laws.trans w e,fun w =>
      (middle r).laws.trans w ((middle r).laws.symm e)⟩
  have w := code paint good
  unfold paint at w
  have a := h.lower r (first_mem (strong r) i)
  have b := h.lower r (first_mem (strong r) j)
  rw [fold_inside (h.upper r a),fold_inside ((weak r).laws.trans same (h.upper r b))] at w
  exact (middle r).laws.trans (w.mp a) ((middle r).laws.symm b)

theorem pack_injective {other : T → Partition n} (h : Nested strong middle weak)
    (g : Nested strong other weak) (e : pack strong middle = pack strong other) :
    middle = other := by
  funext t
  apply Partition.ext
  intro i j
  rw [← h.decode,← g.decode,e]

end FiltrationCode
end CriticalLayers
