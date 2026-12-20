import RN32Proof.PinMotion

open Lean.Grind Std
namespace RN
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
variable {d : Nat} {S : VecD K d → Prop} {p q : VecD K d}
variable {W : CutsD K d} {w : List K} {x y z : K}
variable {c : K}

/-- Only for computing the two pin clearances. These offsets are not added
to the final candidate set. -/
def offsetsD (W : CutsD K d) (p : VecD K d) : List K :=
  0 :: (List.finRange d).flatMap fun i =>
    (W i).map (fun a => a-p i) ++ (W i).map (fun a => p i-a)

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] in
theorem offsets_memD : c ∈ offsetsD W p ↔
    c = 0 ∨ ∃ i, (∃ a ∈ W i, a-p i = c) ∨ ∃ a ∈ W i, p i-a = c := by
  simp [offsetsD]

theorem ClearanceD.offset (h : ClearanceD S p c) (g : OnGrid W S) : c ∈ offsetsD W p := by
  apply Classical.byContradiction
  intro miss
  have ne : c ≠ 0 := fun e => miss (offsets_memD.mpr (.inl e))
  have := h.1
  have pos : 0 < c := by grind
  obtain ⟨δ,hδ,gap⟩ := cut_gapD (offsetsD W p) c
  have wide (x : K) (hx : x ∈ offsetsD W p) (le : c ≤ x) : c+δ ≤ x := by
    have ne' : x ≠ c := by rintro rfl; exact miss hx
    exact (gap x hx).2 (by grind)
  have k : PassD W c (c+δ) p p := by
    intro i a ha
    constructor
    · intro y
      have := wide (a-p i) (offsets_memD.mpr (.inr ⟨i,.inl ⟨a,ha,rfl⟩⟩)) (by grind)
      grind
    intro y
    have := wide (p i-a) (offsets_memD.mpr (.inr ⟨i,.inr ⟨a,ha,rfl⟩⟩)) (by grind)
    grind
  have op := g.pass_open pos k ((h.2 c pos).mpr (by grind))
  have := (h.2 _ (by grind)).mp op
  grind

end RN
