import CriticalLayers.GapTheorem

/-! Finite maxima with zero baseline, and their sharp uniform variation
bound. No choice of an argmax is used to define the projection. -/
open Lean.Grind Std RN Unified
namespace CriticalLayers
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
variable {d : Nat}

namespace Station.Graph
variable {V : Type} {a b c d' e : K} {xs : List V} {f g : V → K}

def Near (a b e : K) := a-e ≤ b ∧ b ≤ a+e

open Classical in
noncomputable def smaller (a b : K) := if a ≤ b then a else b

theorem smaller_spec (a b : K) :
    smaller a b ≤ a ∧ smaller a b ≤ b ∧ (smaller a b = a ∨ smaller a b = b) := by
  unfold smaller; split <;> grind

theorem near_smaller (h : Near a b e) (k : Near c d' e) :
    Near (smaller a c) (smaller b d') e := by
  have := smaller_spec a c
  have := smaller_spec b d'
  unfold Near at *
  grind

noncomputable def peak (xs : List V) (f : V → K) : K :=
  xs.foldr (fun i t => raised t (f i)) 0

omit [LE K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] in
theorem peak_nil (f : V → K) : peak [] f = 0 := rfl

omit [LE K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] in
theorem peak_cons (i : V) (xs : List V) (f : V → K) :
    peak (i::xs) f = raised (peak xs f) (f i) := rfl

theorem peak_ge (xs : List V) (f : V → K) : 0 ≤ peak xs f ∧ ∀ i ∈ xs, f i ≤ peak xs f := by
  induction xs with
  | nil => simp only [peak_nil,List.not_mem_nil]; grind
  | cons y ys ih =>
    rw [peak_cons]
    have := raised_spec (peak ys f) (f y)
    constructor
    · grind
    intro k m
    rcases List.mem_cons.mp m with rfl|h
    · grind
    have := ih.2 k h
    grind

theorem peak_le (n : 0 ≤ a) (b : ∀ i ∈ xs, f i ≤ a) : peak xs f ≤ a := by
  induction xs with
  | nil => exact n
  | cons y ys ih =>
    rw [peak_cons]
    have := raised_spec (peak ys f) (f y)
    have := ih (fun i m => b i (List.mem_cons_of_mem _ m))
    have := b y (by simp)
    grind

theorem peak_pick (pos : 0 < peak xs f) : ∃ i ∈ xs, f i = peak xs f := by
  induction xs with
  | nil => rw [peak_nil] at pos; grind
  | cons y ys ih =>
    rw [peak_cons] at pos ⊢
    rcases (raised_spec (peak ys f) (f y)).2.2 with eq|eq
    · rw [eq] at pos ⊢
      obtain ⟨i,h,v⟩ := ih pos
      exact ⟨i,List.mem_cons_of_mem _ h,v⟩
    exact ⟨y,by simp,eq.symm⟩

theorem near_peak (n : 0 ≤ e) (h : ∀ i, Near (f i) (g i) e) :
    Near (peak xs f) (peak xs g) e := by
  have a := peak_ge xs f
  have b := peak_ge xs g
  have l : peak xs f ≤ peak xs g+e := by
    apply peak_le (by grind)
    intro i m
    have := b.2 i m; have z := h i; unfold Near at z; grind
  have u : peak xs g ≤ peak xs f+e := by
    apply peak_le (by grind)
    intro i m
    have := a.2 i m; have z := h i; unfold Near at z; grind
  unfold Near
  grind

end Station.Graph
end CriticalLayers
