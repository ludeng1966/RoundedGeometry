import CriticalLayers.Contractible
import CriticalLayers.Incidence

/-! Executable front end for two symmetric Boolean matrices. Self-loops
are ignored. No list of edges or eroded cells has to be supplied. -/
open Lean.Grind Std RN Unified
namespace CriticalLayers
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
variable {d : Nat}
open Wiring
namespace Station
variable {V J : Type} {n m : Nat} [DecidableEq V] [DecidableEq J]
variable {L : Layout V J n m} {G : Net V J} {i j k : V} {e : J}
variable {x y z : VecD K (n+m+1)} {r t u : K}

open Margin
namespace Simple

structure Matrices (V : Type) where
  edge : V → V → Bool
  keep : V → V → Bool
  first : ∀ i j, edge i j = edge j i
  second : ∀ i j, keep i j = keep j i

variable (A : Deck V n) (F : Matrices V)

def directed := (pairs A.all A.all).filter
  fun w => decide (w.1 ≠ w.2) && F.edge w.1 w.2

theorem member (i j : V) :
    (i,j) ∈ directed A F ↔ i ≠ j ∧ F.edge i j = true := by
  simp [directed,mem_pairs,A.full]

def net : Net V (Fin 1) where
  arrows := directed A F
  nodup := List.filter_sublist.nodup (pairs_once A.once A.once)
  different := fun i j h => ((member A F i j).mp h).1
  reverse := by
    intro i j u
    obtain ⟨ne,h⟩ := (member A F _ _).mp u
    exact (member A F _ _).mpr ⟨Ne.symm ne,(F.first j i).trans h⟩
  inside := false
  port := fun _ _ => 0
  symmetric := fun _ _ _ => rfl
  marked := F.keep
  shared := fun i j _ => F.second i j
  phase := fun _ => false

def layout : Layout V (Fin 1) n 1 := ⟨A,Deck.fin 1⟩
def compile := makeProgram (layout A) (net A F)

omit [DecidableEq V] in
def Edge (r : K) (i j : V) :=
  i ≠ j ∧ F.edge i j = true ∧ (r < 5/2 ∨ r = 5/2 ∧ F.keep i j = true)

omit [LE K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] in
theorem activates (r : K) : active (net A F) r = Edge F r := by
  funext i j
  apply propext
  simp [active,net,member,Net.live,Edge,rho,and_assoc]

theorem specification (complete : CompleteD K) :
    let U := compile A F
    let pins := fun i => embedPointD (K:=K) (probe (layout A) (net A F) i)
    Star U ∧ U.words.length = n+(directed A F).length ∧
    (∀ (r : K), 0 ≤ r → ∀ i j, ArcD (SafeMargin U.Region r) (pins i) (pins j) ↔
      r ≤ 3 ∧ Walk (Edge F r) (fun _ => True) i j) ∧
    (∀ (r : K), 0 ≤ r → r ≤ 3 → ∀ k,
      Components (SafeMargin U.Region r) k ↔ Count (fun _ => True) (Walk (Edge F r) (fun _ => True)) k) ∧
    (∀ (r : K), 3 < r → ∀ x, ¬ SafeMargin U.Region r x) ∧
    ∀ r : K, 0 ≤ r → r ≤ 3 → ∃ H, Strong 0 1 (SafeMargin U.Region r)
      (Graph.PhysicalGraph (layout A) (net A F) r) H := by
  refine ⟨star_shape _ _,?_,?_,?_,?_,fun _ n0 k => ⟨_,Graph.physical_graph _ _ n0 k⟩⟩
  · simp [compile,word_count,net]
  · intro r n0 i j
    apply (physical_path complete n0 (layout A) (net A F) i j).trans
    rw [Linked,activates]
  · intro r n0 k t
    apply (actual_count complete n0 k (layout A) (net A F) t).trans
    rw [Linked,activates]
  intro r gt x m
  have h := ((physical (layout A) (net A F)).margin r).symm.map x
  have := radius_cap (by grind) (h.mp m)
  grind

end Simple
end Station
end CriticalLayers
