import CriticalLayers.InteriorGates

/-! Two complete six-dimensional instances, and the independent
interior-face realization for an arbitrary number of labels. -/
open Lean.Grind Std RN Unified
namespace CriticalLayers
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
variable {d : Nat}
open Wiring Margin
namespace Station
variable {P Q J : Type} [DecidableEq P] [DecidableEq Q] [DecidableEq J]
variable {n m d : Nat} {f : P → Q} {G : Net (P ⊕ Q) J} {r : K}
open Quotients

namespace Six
def A := Deck.fin 2
def L := floorLayout A A
def single (_ : Fin 2) : Fin 2 := 0
def together := floorProgram A A single
def separate := floorProgram A A id
def p (i : Fin 2) := probe L (floorNet A A id) (.inl i)

theorem six_words :
    together.words.length = 12 ∧ separate.words.length = 12 ∧ Star together ∧ Star separate :=
  ⟨floor_size A A single,floor_size A A id,star_shape L (floorNet A A single),
    star_shape L (floorNet A A id)⟩

theorem opposite_answers (complete : CompleteD K) :
    together.diagram.solve (p 0) (p 1) = some (5/2,true) ∧
    separate.diagram.solve (p 0) (p 1) = some (5/2,false) := by
  constructor
  · exact (floor_fans A A single).solver_matrix complete L 0 1
  exact (floor_fans A A id).solver_matrix complete L 0 1

theorem equal_counts (complete : CompleteD K) :
    ∀ U ∈ [together,separate],
      Components (SafeMargin (InteriorD U.Region) (5/2:K)) 4 ∧
      Components (SafeMargin U.Region (5/2:K)) 2 ∧ Components (SafeOpenD U.Region (5/2:K)) 1 := by
  intro U h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact (floor_fans A A single).critical_three_counts complete 0 A L
  exact (floor_fans A A id).critical_three_counts complete 0 A L

theorem equal_field (complete : CompleteD K) :
    ∃ c : VecD K 6 → K, FieldOf together.Region c ∧ FieldOf separate.Region c := by
  obtain ⟨c,h⟩ := floor_fields complete A A id
  exact ⟨c,h single,h id⟩

def I := phaseLayout A A
def alt (f : Fin 2 → Fin 2) := phaseNet A A 0 0 f
def test (f : Fin 2 → Fin 2) := makeProgram I (alt f)
def pt (f : Fin 2 → Fin 2) (i : Fin 2) := probe I (alt f) (.inl i)

theorem interior_example (complete : CompleteD K) :
    (test single).words = (test id).words ∧ (test single).words.length = 20 ∧
    (test single).diagram.solve (pt single 0) (pt single 1) = some (2,true) ∧
    (test id).diagram.solve (pt id 0) (pt id 1) = some (2,false) ∧
    (∃ c : VecD K 9 → K, FieldOf (Region I (alt single)) c ∧ FieldOf (Region I (alt id)) c) := by
  obtain ⟨c,h⟩ := phase_fields complete A A 0 0
  exact ⟨rfl,(phase_words A A 0 0 single id).2,
    (phase_fans A A 0 0 single).solver_matrix complete I 0 1,
    (phase_fans A A 0 0 id).solver_matrix complete I 0 1,c,h single,h id⟩

end Six

theorem phase_realization (complete : CompleteD K) (n : Nat) (z : Fin n) :
    let D := Deck.fin n
    let L := phaseLayout D D
    ∃ c : VecD K (n+n+n*n+1) → K, ∀ a : Partition n,
      let H := phaseNet D D z z a.label
      let U := makeProgram L H
      let pts := fun i => embedPointD (K:=K) (probe L H (.inl i))
      Star U ∧ U.words = (makeProgram L (phaseNet D D z z id)).words ∧
      U.words.length = n+n+4*(n*n) ∧ FieldOf (Region L H) c ∧
      (∀ (mode : Mode) (r : K), 0 ≤ r → Components (mode.track U.Region r) (counts (n+n) n true mode r)) ∧
      (∀ i j (r : K), 0 ≤ r → (ArcD (SafeMargin U.Region r) (pts i) (pts j) ↔
        r ≤ 3 ∧ (i=j ∨ r < 2 ∨ r = 2 ∧ a.rel i j))) ∧
      (∀ i j, a.rel i j → ArcD (fun x => SafeMargin U.Region 2 x ∧
        SafeMargin (InteriorD (Internal.PhysicalBox U)) 2 x) (pts i) (pts j)) := by
  let D := Deck.fin n
  let L := phaseLayout D D
  obtain ⟨c,h⟩ := phase_fields complete D D z z
  refine ⟨c,?_⟩
  intro a
  let H := phaseNet D D z z a.label
  have fan := phase_fans D D z z a.label
  have words := phase_words D D z z a.label id
  dsimp only
  refine ⟨star_shape _ _,words.1,words.2,h _,fun mode _ n0 =>
    fan.all_radii_counts complete z D L mode n0,?_,?_⟩
  · intro i j r n0
    apply (fan.physical_matrix complete z z L (.inl i) (.inl j) n0).trans
    simp [colour,a.label_iff,rho,phaseNet]
  intro i j rel
  have path := (fan.middle K (.inl i) (.inl j)).mpr ((a.label_iff i j).mpr rel)
  exact Internal.critical_inside (H:=H) rfl L path

end Station
end CriticalLayers
