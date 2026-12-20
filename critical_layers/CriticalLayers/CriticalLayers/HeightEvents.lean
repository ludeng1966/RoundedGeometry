import CriticalLayers.HeightClasses

/-! An event is identified by a radius appearing in the table and
the least label in a weak class at that radius. Only events containing
a tie are listed. A child represents a strict class under its parent. -/
open Lean.Grind Std RN
namespace CriticalLayers.Profile
open Station FiltrationCode
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
variable {n : Nat} {H : Matrix K n} {B : Bits n} {i j k : Fin n} {r : K} {full : Bool}
variable [DecidableLE K] [DecidableLT K] [DecidableEq K]
variable {z : K × Fin n}


def node (H : Matrix K n) (i j : Fin n) := (H i j,parent H (H i j) i)

def events (H : Matrix K n) :=
  uniqueList ((pairs (List.finRange n) (List.finRange n)).map (fun p => node H p.1 p.2))

def children (H : Matrix K n) (z : K × Fin n) :=
  (List.finRange n).filter (fun i => decide
    (z.1 ≤ H i i ∧ parent H z.1 i = z.2 ∧ leaderAt H z.1 i = i))

def optional (H : Matrix K n) (full : Bool) (z : K × Fin n) :=
  (children H z).filter (fun i => full && decide (H i i = z.1))

abbrev Options (H : Matrix K n) (full : Bool) (z : K × Fin n) :=
  Selection (children H z) (optional H full z)

abbrev Schedule (H : Matrix K n) (full : Bool) := Sections (Options H full) (events H)

noncomputable def localCount (H : Matrix K n) (full : Bool) (z : K × Fin n) :=
  factor (children H z).length (optional H full z).length

noncomputable def cost (H : Matrix K n) (full : Bool) :=
  ((events H).map (localCount H full)).prod

omit [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K] [DecidableLT K] in
theorem in_events (H : Matrix K n) (i j : Fin n) : node H i j ∈ events H :=
  unique_mem.mpr (List.mem_map.mpr ⟨(i,j),
    mem_pairs.mpr ⟨List.mem_finRange _,List.mem_finRange _⟩,rfl⟩)

omit [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K] [DecidableLT K] in
theorem event_origin (m : z ∈ events H) : ∃ i j, node H i j = z := by
  obtain ⟨⟨i,j⟩,_,e⟩ := List.mem_map.mp (unique_mem.mp m)
  exact ⟨i,j,e⟩

omit [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K] [DecidableEq K] in
theorem mem_child :
    i ∈ children H z ↔ z.1 ≤ H i i ∧ parent H z.1 i = z.2 ∧ leaderAt H z.1 i = i := by
  simp [children]

omit [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K] in
theorem mem_optional : i ∈ optional H full z ↔ i ∈ children H z ∧ full = true ∧ H i i = z.1 := by
  simp [optional]

omit [DecidableEq K] in
theorem Good.child (g : Good H) (h : r ≤ H i i) :
    leaderAt H r i ∈ children H (r,parent H r i) :=
  mem_child.mpr ⟨g.above h,g.same_parent _ _,g.fixed _ _⟩

omit [DecidableLE K] [DecidableEq K] in
theorem Good.living (g : Good H) (h : r < H i i) :
    r < H (leaderAt H r i) (leaderAt H r i) := by
  rcases g.own r i with e|l
  · rwa [← e]
  have := g.symm i (leaderAt H r i)
  have := g.diagonal (leaderAt H r i) i
  grind

omit [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K] in
theorem options_count (H : Matrix K n) (full : Bool) (z : K × Fin n) :
    Nonempty (Deck (Options H full z) (localCount H full z)) := by
  have a : (children H z).Nodup := (List.nodup_finRange n).sublist (List.filter_sublist)
  exact Selection.capacity a (a.sublist List.filter_sublist) (fun {_} m => (mem_optional.mp m).1)

omit [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K] in
theorem product_count (H : Matrix K n) (full : Bool) :
    Nonempty (Deck (Schedule H full) (cost H full)) :=
  bundle _ (options_count H full) (unique_nodup _)

end CriticalLayers.Profile
