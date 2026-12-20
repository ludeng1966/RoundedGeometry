import RN32Proof.Fast.SummaryView
import RN32Proof.Rails
namespace RN

def AmalgOK (stmt : Stmt) (rail : Bool) (lo hi : Int) (lhs rhs : Nat) :=
  (∀ word, word < stmt.words.size → lhs.testBit word → rhs.testBit word → RodD stmt rail lo hi word) ∧
  ∀ word, word < stmt.words.size → lhs.testBit word → ¬ rhs.testBit word →
    ∀ other, other < stmt.words.size → rhs.testBit other → ¬ lhs.testBit other →
      ApartD stmt rail lo hi word other

abbrev EntryExact (stmt : Stmt) (rail : Bool) (lo hi : Int) (mask : Nat) (part : Summary) :=
  SummaryExact (masked stmt rail lo hi mask) stmt.words.size lo hi part

theorem identity_layout (width : Nat) (lo hi : Int) (idx : Nat) (bound : idx < 2*width+2) :
    (Array.range (2*width+2))[idx]! < 2*width+2 ∧
    slotCode width lo hi (Array.range (2*width+2))[idx]! = slotCode width lo hi idx := by
  simp [getElem!_pos,bound]

variable {stmt : Stmt} {rail : Bool} {lo mid hi period times : Int} {mask lhs rhs : Nat}
  {first second : Summary}

theorem summary_amalg (valid : AmalgOK stmt rail lo hi lhs rhs)
    (left : EntryExact stmt rail lo hi lhs first)
    (right : EntryExact stmt rail lo hi rhs second) :
    EntryExact stmt rail lo hi (lhs ||| rhs) (amalg stmt.words.size first second) := by
  obtain ⟨frameL,exL,closedL,viewL⟩ := left
  obtain ⟨frameR,exR,closedR,viewR⟩ := right
  let width := stmt.words.size
  let size := 2*width+2
  let links := (portLinks size first id ++ portLinks size second id).toArray
  have fit (idx) (bound : idx < size) :
      id idx < size ∧ slotCode width lo hi (id idx) = slotCode width lo hi idx := ⟨bound,rfl⟩
  have full (idx) (bound : idx < size) (_ : Port width lo hi (slotCode width lo hi idx)) :
      ∃ pos < size, id pos = idx := ⟨idx,bound,rfl⟩
  have sim : Simulation size (slotCode width lo hi) (relation links.toList)
      (relation (frameL.es ++ frameR.es)) := by
    have cat (left right : List Edge) :
        relation (left ++ right) = unionG (relation left) (relation right) := by
      funext src dst; simp [relation,unionG]
    simp only [links,cat]
    exact sim_union (view_links viewL (fun _ live => ((exL.1.1 _).mp live).2) fit full)
      (view_links viewR (fun _ live => ((exR.1.1 _).mp live).2) fit full)
  unfold amalg
  dsimp only
  rw [fastSummarize_eq]
  have separate : SeparateD stmt rail lo hi lhs rhs :=
    fun word other bound limit left onlyL right onlyR =>
      valid.2 word bound left onlyL other limit right onlyR
  refine ⟨_,masked_amalg_exact valid.1 separate exL exR,?_,
    summarize_view _ sim (by simp) (identity_layout _ _ _)⟩
  exact (all_visible_summary sim _).trans (by simp [closedL,closedR])

theorem summary_join (lower : lo < mid) (upper : mid < hi)
    (left : EntryExact stmt rail lo mid mask first)
    (right : EntryExact stmt rail mid hi mask second) :
    EntryExact stmt rail lo hi mask (fastJoinSummary stmt.words.size first second) := by
  obtain ⟨frameL,exL,closedL,viewL⟩ := left
  obtain ⟨frameR,exR,closedR,viewR⟩ := right
  let width := stmt.words.size
  let decodeAt := seamCode width lo mid hi
  have sim := sim_join lower upper exL exR viewL viewR
  have layout := fun idx bound => (seam_layout width lo mid hi idx bound).2.2
  have len : (exposed width).size = 2*width+2 := by simp [exposed]
  have member (idx) : idx ∈ (exposed width).toList ↔
      ∃ pos < 2*width+2, (exposed width)[pos]! = idx := by
    rw [List.mem_iff_getElem]
    constructor
    · rintro ⟨pos,bound,rfl⟩
      have limit : pos < (exposed width).size := by simpa using bound
      exact ⟨pos,by omega,by simp [getElem!_pos,limit]⟩
    · rintro ⟨pos,bound,rfl⟩
      exact ⟨pos,by simp [len,bound],by simp [getElem!_pos,show pos < (exposed width).size by omega]⟩
  have bounded (idx) (mem : idx ∈ (exposed width).toList) : idx < 3*width+2 := by
    obtain ⟨pos,bound,rfl⟩ := (member idx).mp mem
    exact (layout pos bound).1
  have rangeEq (vertex) : vertex ∈ sites width lo hi ↔
      ∃ idx ∈ (exposed width).toList, decodeAt idx = vertex := by
    change (fun idx => idx ∈ sites width lo hi) vertex ↔ _
    rw [sites_spec,slotCode_range]
    constructor
    · rintro ⟨pos,bound,rfl⟩
      exact ⟨_,(member _).mpr ⟨pos,bound,rfl⟩,(layout pos bound).2⟩
    · rintro ⟨idx,mem,rfl⟩
      obtain ⟨pos,bound,rfl⟩ := (member idx).mp mem
      exact ⟨_,bound,(layout pos bound).2.symm⟩
  have count := sim_hidden_count sim _ (· ∈ sites width lo hi) bounded rangeEq
    (vanished_basis _ _) (vanished_basis _ _)
  unfold fastJoinSummary
  rw [fastSummarize_eq]
  refine ⟨_,mask_join lower upper exL exR,?_,?_⟩
  · change first.closed+second.closed+_ = frameL.closed+frameR.closed+_
    rw [closedL,closedR,count]
  · have trace := contract_trace (frameL.es ++ frameR.es) (sites width lo hi)
      (frameL.closed+frameR.closed)
    rw [sites_spec] at trace
    exact view_restrict (summarize_view _ sim len layout) trace

theorem view_move {width : Nat} {frame : Frame} (offset : Int)
    (view : PortView width lo hi first (relation frame.es)) :
    PortView width (lo+offset) (hi+offset) first
      (relation (renameFrame (move width offset) frame).es) := by
  have inv := move_inv width offset
  have rev (idx) : move width offset (move width (-offset) idx) = idx := by
    simpa using move_inv width (-offset) idx
  have slot (idx) (bound : idx < 2*width+2) :
      move width (-offset) (slotCode width (lo+offset) (hi+offset) idx) = slotCode width lo hi idx := by
    unfold slotCode
    split
    · rw [move_code _ _ _ _ (by omega)]; congr 1; omega
    split
    · rw [move_code _ _ _ _ (by omega)]; congr 1; omega
    simp [move,show idx-2*width < 2 by omega]
  rw [renamed inv rev]
  refine ⟨view.length,fun idx bound => ?_,fun idx bound active => ?_,
    fun left hl right hr active path => ?_⟩
  · rw [pull_inc inv,slot idx bound,view.active idx bound]
  · obtain ⟨limit,path⟩ := view.target idx bound active
    refine ⟨limit,?_⟩
    rw [pull_walk inv rev,slot _ bound,slot _ limit]
    exact path
  · rw [pull_walk inv rev,slot _ hl,slot _ hr] at path
    exact view.same left hl right hr active path

theorem summary_repeat (valid : AppendOK stmt rail lo hi period times mask)
    (left : EntryExact stmt rail lo (hi-period) mask first)
    (right : EntryExact stmt rail lo (lo+period) mask second) :
    EntryExact stmt rail lo hi mask (fastJoinSummary stmt.words.size first second) := by
  have := (append_bounds valid).1
  have := valid.1
  apply summary_join (mid:=hi-period) (by omega) (by omega) left
  obtain ⟨frame,exactFrame,closed,view⟩ := right
  have shifted := view_move (hi-lo-period) view
  rw [show lo+(hi-lo-period) = hi-period by omega,
    show lo+period+(hi-lo-period) = hi by omega] at shifted
  exact ⟨_,mask_copy valid exactFrame,closed,shifted⟩

end RN
