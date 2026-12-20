import RN32Proof.Representatives
import RN32Proof.Fast.Classes
namespace RN

structure PaintState where
  classes : ClassTable
  active : Array Bool
  valid : Bool

def paintStep (size : Nat) (edge : Edge) (state : PaintState) : PaintState :=
  if edge.1 < size ∧ edge.2 < size then
    ⟨linkClasses edge state.classes,
      (state.active.setIfInBounds edge.1 true).setIfInBounds edge.2 true,state.valid⟩
  else {state with valid := false}

def paintTable (size : Nat) (edges : Array Edge) :=
  edges.foldr (paintStep size) ⟨initClasses size,Array.replicate size false,true⟩

def tableColor (state : PaintState) (idx : Nat) :=
  state.classes.groups[state.classes.owner[idx]!]!.tag

def portIndex (size : Nat) (ports : List Nat) (start : Nat := 0) :=
  (ports.zipIdx start).foldr (fun pair table => table.setIfInBounds pair.1 pair.2)
    (Array.replicate size (start + ports.length))

def fastSummarize (size : Nat) (out : Array Nat) (edges : Array Edge) (base : Nat) : Summary :=
  let state := paintTable size edges
  if state.valid && out.all (· < size) then
    let color := tableColor state
    let first := portIndex size (out.toList.map color)
    let hiddenRoots := (Array.range size).filter fun idx =>
      state.active[idx]! && color idx == idx && !(first[idx]! < out.size)
    ⟨out.map (fun idx => if state.active[idx]! then Int.ofNat first[color idx]! else -1),
      base + hiddenRoots.size⟩
  else summarize size out edges base

theorem paintTable_spec (size : Nat) (edges : Array Edge) :
    let state := paintTable size edges
    (state.valid = true ↔ ∀ edge ∈ edges.toList, edge.1 < size ∧ edge.2 < size) ∧
    (state.valid = true → ClassInvariant size (colors edges.toList) state.classes ∧
      state.active.size = size ∧
      ∀ idx < size, state.active[idx]! = true ↔ idx ∈ vertices edges.toList) := by
  unfold paintTable
  rw [← Array.foldr_toList]
  generalize edges.toList = links
  induction links with
  | nil =>
    refine ⟨by simp,fun _ => ⟨initClasses_spec _,by simp,fun idx hi => ?_⟩⟩
    simp [getElem!_pos,hi,vertices]
  | cons edge tail ih =>
    rw [List.foldr_cons]
    dsimp only [paintStep]
    split
    · rename_i bound
      refine ⟨by simp only [ih.1,List.forall_mem_cons,and_iff_right bound],fun valid => ?_⟩
      obtain ⟨classes,length,lookup⟩ := ih.2 valid
      have mergeEq : colors (edge :: tail) = merge (colors tail) edge := by cases edge; rfl
      rw [mergeEq]
      refine ⟨linkClasses_spec classes bound.1 bound.2,by simp [length],fun idx hi => ?_⟩
      rw [write_read _ _ _ _ (by simp [length,hi]),write_read _ _ _ _ (by omega)]
      have old := lookup idx hi
      simp only [vertices,List.flatMap_cons,List.cons_append,List.nil_append,List.mem_cons] at old ⊢
      grind
    · rename_i invalid
      simp only [List.forall_mem_cons,Bool.false_eq_true,false_implies,and_true,false_iff]
      exact fun all => invalid all.1

theorem portIndex_spec (size : Nat) (ports : List Nat) (start : Nat) :
    (portIndex size ports start).size = size ∧ ∀ idx < size,
      (portIndex size ports start)[idx]! = start + ports.idxOf idx := by
  induction ports generalizing start with
  | nil =>
    refine ⟨by simp [portIndex],fun idx hi => ?_⟩
    simp [portIndex,getElem!_pos,hi]
  | cons head tail ih =>
    obtain ⟨len,atIndex⟩ := ih (start+1)
    have eq : portIndex size (head::tail) start =
        (portIndex size tail (start+1)).setIfInBounds head start := by
      simp only [portIndex,List.zipIdx_cons,List.foldr_cons,List.length_cons]
      rw [show start + (tail.length+1) = start+1+tail.length by omega]
    rw [eq]
    refine ⟨by simp [len],fun idx hi => ?_⟩
    have prior := atIndex idx hi
    rw [getElem!_pos _ _ (by omega)] at prior
    rw [getElem!_pos _ _ (by simp [len,hi]),Array.getElem_setIfInBounds (by omega),prior,
      List.idxOf_cons]
    simp only [beq_iff_eq]
    split <;> omega

theorem fastSummarize_eq (size : Nat) (out : Array Nat) (edges : Array Edge) (base : Nat) :
    fastSummarize size out edges base = summarize size out edges base := by
  dsimp only [fastSummarize]
  split
  case isFalse => rfl
  rename_i allowed
  simp only [Bool.and_eq_true,Array.all_eq_true_iff_forall_mem,decide_eq_true_eq] at allowed
  let links := edges.toList
  let state := paintTable size edges
  let color := tableColor state
  have spec := paintTable_spec size edges
  obtain ⟨classes,_,lookup⟩ := spec.2 allowed.1
  have tag (idx) (bound : idx < size) : color idx = colors links idx := classes.exactTag idx bound
  have bound (idx) (mem : idx ∈ vertices links) : idx < size := by
    obtain ⟨edge,he,hm⟩ := List.mem_flatMap.mp mem
    have := spec.1.mp allowed.1 edge he
    simp at hm; omega
  have root (idx) (mem : idx ∈ vertices links) : colors links idx ∈ vertices links := by
    rw [vertex_iff] at mem ⊢
    exact (walk_incident (colors_walk _ _)).mp mem
  have changeOut : out.toList.map color = out.toList.map (colors links) :=
    List.map_congr_left fun idx mem => tag idx (allowed.2 idx (by simpa using mem))
  let visible := out.toList.map (colors links)
  let first := portIndex size visible
  have atFirst (idx) (hi : idx < size) : first[idx]! = visible.idxOf idx := by
    simpa [first] using (portIndex_spec size visible 0).2 idx hi
  let check := fun idx : Nat => state.active[idx]! && color idx == idx && !(first[idx]! < out.size)
  have membership (idx) : idx ∈ (List.range size).filter check ↔ idx ∈ vanished links out.toList := by
    rw [List.mem_filter,List.mem_range,vanished_eq,(distinct_spec _).2,List.mem_filter]
    change _ ↔ idx ∈ (vertices links).map (colors links) ∧ (!visible.contains idx) = true
    by_cases hi : idx < size
    · have len : out.size = visible.length := by simp [visible]
      simp only [check,tag idx hi,state,Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true',
        decide_eq_true_eq,← Bool.not_eq_true,List.contains_iff_mem,atFirst idx hi,len,
        List.idxOf_lt_length_iff,lookup idx hi,List.mem_map,hi,true_and]
      constructor
      · rintro ⟨⟨mem,eq⟩,notVis⟩; exact ⟨⟨idx,mem,eq⟩,notVis⟩
      · rintro ⟨⟨val,mem,rfl⟩,notVis⟩; exact ⟨⟨root val mem,fixed_color _ _⟩,notVis⟩
    · exact iff_of_false (fun hyp => hi hyp.1) (fun hyp => by
        obtain ⟨val,mem,rfl⟩ := List.mem_map.mp hyp.1
        exact hi (bound _ (root val mem)))
  have count : ((Array.range size).filter check).size = (vanished links out.toList).length := by
    rw [← Array.length_toList,Array.toList_filter,Array.toList_range]
    have nd : ((List.range size).filter check).Nodup := List.Pairwise.filter _ List.nodup_range
    have uniq : (vanished links out.toList).Nodup := (distinct_spec _).1
    exact Nat.le_antisymm (nd.length_le_of_subset fun idx => (membership idx).mp)
      (uniq.length_le_of_subset fun idx => (membership idx).mpr)
  dsimp only [summarize]
  rw [changeOut]
  rw [count]
  congr 1
  apply Array.map_congr_left
  intro idx mem
  have hi := allowed.2 idx mem
  simp only [label_eq,lookup idx hi,tableColor,classes.exactTag idx hi]
  split
  · rename_i live
    exact congrArg Int.ofNat (atFirst _ (bound _ (root idx live)))
  · rfl

def fastJoinSummary (width : Nat) (lhs rhs : Summary) :=
  fastSummarize (3*width+2) (exposed width) (seamEdges width lhs rhs) (lhs.closed+rhs.closed)

theorem fastJoinSummary_eq (width : Nat) (lhs rhs : Summary) :
    fastJoinSummary width lhs rhs = joinSummary width lhs rhs :=
  fastSummarize_eq _ _ _ _

end RN
