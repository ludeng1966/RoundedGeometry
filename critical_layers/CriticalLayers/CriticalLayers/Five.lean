import CriticalLayers.Examples

/-! A smaller, fully concrete pair. The permutation fixes the first
probe and interchanges the second with an auxiliary station. -/
open Lean.Grind Std RN Unified
namespace CriticalLayers
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
variable {d : Nat}
open Wiring Margin
namespace Station
variable {P Q J : Type} [DecidableEq P] [DecidableEq Q] [DecidableEq J]
variable {n m d : Nat} {f : P → Q} {G : Net (P ⊕ Q) J} {r : K}

namespace Five

def A := Deck.fin 1
def B := Bits.rights
def L := floorLayout A B
def net (b : Bool) := floorNet A B (fun _ => b)
def sample (b : Bool) := makeProgram L (net b)
def p := probe L (net true) (.inl 0)
def q := probe L (net true) (.inr true)
def aux := probe L (net true) (.inr false)
def swap : Perm (Fin 1 ⊕ Bool) :=
  ⟨Sum.map id Bool.not,Sum.map id Bool.not,
    by intro x; cases x <;> simp,by intro x; cases x <;> simp⟩

theorem flip : Rename (net true) (net false) swap := by
  refine ⟨rfl,rfl,?_,fun _ _ => rfl,?_⟩
  · intro i j; cases i <;> cases j <;> simp [net,floorNet,directed_iff,cross,swap]
  rintro (i|i) (j|j)
  · rfl
  · cases j <;> rfl
  · cases i <;> rfl
  cases i <;> cases j <;> rfl

theorem iso (K : Type) [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K]
    [OrderedRing K] :
    let σ := L.axesPerm swap
    σ.act p = p ∧ σ.act q = aux ∧
    ∀ m : Quotients.Mode, ∀ r : K, Matches (m.track (sample true).Region r)
      (m.track (sample false).Region r) σ.act σ.symm.act :=
  ⟨flip.probes L (.inl 0),flip.probes L (.inr true),flip.all_tracks L⟩

theorem diagram (complete : CompleteD K) (b : Bool) :
    Star (sample b) ∧ (sample b).words.length = 7 ∧
    (sample b).diagram.solve p q = some (5/2,b) ∧
    (∀ r : K, 0 ≤ r → (ArcD (SafeMargin (sample b).Region r) (embedPointD p)
      (embedPointD q) ↔ r < 5/2 ∨ r = 5/2 ∧ b = true)) ∧
    (∀ m : Quotients.Mode, ∀ r : K, 0 ≤ r →
      Components (m.track (sample b).Region r) (counts 3 2 false m r)) := by
  have h := floor_fans A B (fun _ => b)
  refine ⟨star_shape L (net b),floor_size A B _,?_,?_,fun m _ n0 =>
    h.all_radii_counts complete 0 B L m n0⟩
  · apply (h.solver_pair_answer complete L 0 (.inl 0) (.inr true)).trans
    cases b <;> rfl
  intro r n0
  apply (h.physical_matrix complete 0 false L (.inl 0) (.inr true) n0).trans
  simp [colour,rho,floorNet]
  grind

theorem common (complete : CompleteD K) :
    ∃ c : VecD K 5 → K, ∀ b, FieldOf (sample b).Region c := by
  obtain ⟨c,h⟩ := floor_fields complete A B (fun _ => false)
  exact ⟨c,fun b => h (fun _ => b)⟩

end Five
end Station
end CriticalLayers
