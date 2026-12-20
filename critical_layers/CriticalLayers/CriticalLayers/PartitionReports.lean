import CriticalLayers.StationCounts

/-! Read the *actual* solver result by uniqueness of its specification.
The word list never depends on the queried pair. -/
open Lean.Grind Std RN Unified
namespace CriticalLayers
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
variable {d : Nat}
open Wiring Margin
namespace Station
variable {P Q J : Type} [DecidableEq P] [DecidableEq Q] [DecidableEq J]
variable {n m d : Nat} {f : P → Q} {G : Net (P ⊕ Q) J} {r : K}

theorem answer_of_spectrum {S : VecD K d → Prop} {x y : VecD K d}
    {o : Option (Rat × Bool)} (spec : AnswerSpecD S x y o)
    (a : Rat) (bit : Bool) (pos : 0 < ratLineD (K:=K) a)
    (ok : ∀ r, 0 ≤ r → (ArcD (SafeMargin S r) x y ↔
      r < ratLineD a ∨ r = ratLineD a ∧ bit = true)) : o = some (a,bit) := by
  apply spec.unique
  have zero := (ok 0 (by grind)).mpr (.inl pos)
  rw [safe_zeroD] at zero
  refine ⟨⟨zero,by grind,fun u n h => (ok u n).mpr (.inl h),?_⟩,?_⟩
  · intro u n h
    have := (ok u n).mp h
    grind
  rw [ok _ (by grind)]
  grind

theorem Fans.solver_pair_answer (h : Fans G f) (complete : CompleteD K)
    (L : Layout (P ⊕ Q) J n m) (p : P) (i j : P ⊕ Q) :
    let H := makeProgram L G
    H.diagram.solve (probe L G i) (probe L G j) =
      if i=j then some (3,true)
      else some (rho Rat G.inside,decide (colour f i = colour f j)) := by
  let H := makeProgram L G
  let x := probe L G i
  let y := probe L G j
  have spec := Program.correct complete (by omega) H x y
  have eq (t : K) (nt : 0 ≤ t) := h.physical_matrix complete p (f p) L i j nt
  have := rho_bounds K G.inside
  dsimp only
  split
  · next same =>
    apply answer_of_spectrum spec 3 true (by rw [cast3]; grind)
    intro t nt
    rw [cast3]
    exact (eq t nt).trans (by grind)
  next ne =>
    apply answer_of_spectrum spec (rho Rat G.inside) _ (by rw [cast_rho]; grind)
    intro t nt
    rw [cast_rho,decide_eq_true_eq]
    exact (eq t nt).trans (by grind)

theorem Fans.solver_matrix (h : Fans G f) (complete : CompleteD K)
    (L : Layout (P ⊕ Q) J n m) (a b : P) :
    let H := makeProgram L G
    H.diagram.solve (probe L G (.inl a)) (probe L G (.inl b)) =
      if a=b then some (3,true) else some (rho Rat G.inside,decide (f a=f b)) := by
  dsimp only
  rw [h.solver_pair_answer complete L a]
  by_cases w : a=b <;> simp [colour,w]
  apply Bool.eq_iff_iff.mpr
  exact Iff.trans (decide_eq_true_iff) decide_eq_true_iff.symm

theorem Fans.report_all (h : Fans G f) (complete : CompleteD K)
    (L : Layout (P ⊕ Q) J n m) (a b : P) (t : K) :
    reportsD ((makeProgram L G).diagram.solve (probe L G (.inl a)) (probe L G (.inl b))) t ↔
      0 ≤ t ∧ t ≤ 3 ∧ (a=b ∨ t < rho K G.inside ∨ t = rho K G.inside ∧ f a = f b) := by
  rw [← Program.spectrum complete (by omega)]
  apply and_congr_right
  intro nt
  rw [h.physical_matrix complete a (f a) L _ _ nt]
  simp [colour]

end Station
end CriticalLayers
