import RN32Proof.Fast.SummaryOps
namespace RN

theorem live_self_touch {dim : Nat} {box : Box dim} (rail : Bool) (live : liveND box) :
    touch rail box box := by
  have hit (axis) : overlap (box axis) (box axis) := by
    simpa [overlap,Seg.live] using live axis
  rw [touch_spec]
  unfold contactP
  split
  · refine ⟨fun axis => ?_,fun axis _ miss => False.elim (miss (hit axis))⟩
    have := live axis
    simp only [near,Seg.live,Bool.and_eq_true,decide_eq_true_eq] at *
    omega
  · exact .inl fun axis => by simp [owns,hit axis]

theorem swap_touch {dim : Nat} {first second : Box dim} {rail : Bool}
    (contact : touch rail first second) : touch rail second first := by
  rw [touch_spec] at contact ⊢
  unfold contactP at *
  split at contact
  · rename_i mode
    rw [ite_eq_left mode]
    have flip (axis) : overlap (second axis) (first axis) = overlap (first axis) (second axis) :=
      Bool.and_comm _ _
    simp only [flip]
    exact ⟨fun axis => by simpa only [near,Bool.and_comm] using contact.1 axis,contact.2⟩
  · rename_i mode
    rw [ite_eq_right mode]
    exact contact.symm

theorem slot_block {width idx : Nat} {lo hi : Int} (bound : idx < 2*width) (ordered : lo ≤ hi) :
    Here width lo hi (slotCode width lo hi idx) ∧
    layer width (slotCode width lo hi idx) = slotHeight width lo hi idx ∧
    wordAt width (slotCode width lo hi idx) = slotWord width idx := by
  have hw : slotWord width idx < width := by unfold slotWord; split <;> omega
  have eq : slotCode width lo hi idx = code width (slotHeight width lo hi idx) (slotWord width idx) := by
    simp only [slotCode,slotHeight,slotWord,ite_eq_left bound]
    split <;> rfl
  rw [eq]
  obtain ⟨height,word⟩ := decode width (slotHeight width lo hi idx) (slotWord width idx) (by omega)
  refine ⟨⟨by unfold code; omega,by omega,?_⟩,height,word⟩
  rw [height]
  unfold slotHeight
  split <;> omega

theorem slot_pin {width idx : Nat} (lo hi : Int) (lower : 2*width ≤ idx) :
    slotCode width lo hi idx = idx-2*width := by
  simp [slotCode,show ¬idx < width by omega,show ¬idx < 2*width by omega]

variable {stmt : Stmt} {rail : Bool} {lo hi : Int} {mask idx : Nat}

theorem leaf_cache (ordered : lo ≤ hi) (bound : idx < 2*stmt.words.size)
    (enabled : mask.testBit (slotWord stmt.words.size idx)) :
    (leafBoxes stmt rail lo hi mask)[idx]! =
      Array.ofFn (block stmt rail (slotCode stmt.words.size lo hi idx)) := by
  obtain ⟨_,height,word⟩ := slot_block bound ordered
  unfold leafBoxes
  dsimp only
  rw [getElem!_pos _ _ (by simp [bound]),Array.getElem_map,Array.getElem_range]
  simp [enabled,block,height,word,gridCell_eq]

theorem leaf_live_iff (ordered : lo ≤ hi) :
    idx ∈ liveSlots stmt.words.size mask (leafBoxes stmt rail lo hi mask) ↔
    idx < 2*stmt.words.size ∧ liveND (block stmt rail (slotCode stmt.words.size lo hi idx)) ∧
      keeps stmt.words.size mask (slotCode stmt.words.size lo hi idx) := by
  simp only [liveSlots,List.mem_filter,List.mem_range,Bool.and_eq_true]
  by_cases bound : idx < 2*stmt.words.size
  · obtain ⟨here,_,word⟩ := slot_block bound ordered
    simp only [keeps,word,show ¬slotCode stmt.words.size lo hi idx < 2 by have := here.1; omega,
      false_or,bound,true_and]
    by_cases enabled : mask.testBit (slotWord stmt.words.size idx) = true
    · rw [leaf_cache ordered bound enabled]
      simp only [Array.all_eq_true_iff_forall_mem,Array.mem_ofFn]
      simp [enabled,liveND,Seg.live]
    · simp [enabled]
  · simp [bound]

theorem leaf_box_eq (ordered : lo ≤ hi)
    (live : idx ∈ liveSlots stmt.words.size mask (leafBoxes stmt rail lo hi mask)) :
    leafBox (Dim stmt) (leafBoxes stmt rail lo hi mask) idx =
      block stmt rail (slotCode stmt.words.size lo hi idx) := by
  obtain ⟨bound,_,_⟩ := (leaf_live_iff ordered).mp live
  have enabled := (Bool.and_eq_true_iff.mp (List.mem_filter.mp live).2).1
  funext axis
  simp only [leafBox,leaf_cache ordered bound enabled]
  rw [getElem!_pos _ _ (by simp),Array.getElem_ofFn]

theorem leaf_pins_iff (ordered : lo ≤ hi)
    (live : idx ∈ liveSlots stmt.words.size mask (leafBoxes stmt rail lo hi mask)) (pin : Nat) :
    pin ∈ leafPins stmt (stmt.pts.map (admissible stmt rail)) (slotHeight stmt.words.size lo hi idx)
      (leafBox (Dim stmt) (leafBoxes stmt rail lo hi mask) idx) ↔
      marked stmt rail (slotCode stmt.words.size lo hi idx) pin := by
  have bound := ((leaf_live_iff ordered).mp live).1
  rw [leaf_box_eq ordered live]
  simp only [leafPins,List.mem_filter,List.mem_range,Nat.lt_min,Bool.and_eq_true,
    beq_iff_eq,marked,(slot_block bound ordered).2.1]
  by_cases limit : pin < stmt.pts.size
  · rw [getElem!_pos _ _ (by simp [limit]),Array.getElem_map,getElem!_pos stmt.pts pin limit]
    grind
  · grind

theorem leaf_slot_range (short : hi-lo ≤ 1) {vertex : Nat}
    (active : incident (masked stmt rail lo hi mask) vertex) :
    ∃ pos < 2*stmt.words.size+2, slotCode stmt.words.size lo hi pos = vertex := by
  apply (slotCode_range _ _ _ _).mp
  have := (located_mask active).1
  unfold Here Port at *
  omega

theorem masked_symm {src dst : Nat} (cellDst : 2 ≤ dst)
    (edge : masked stmt rail lo hi mask src dst) : masked stmt rail lo hi mask dst src := by
  obtain ⟨⟨here,live,mark|⟨there,other,lower,upper,contact⟩⟩,left,right⟩ := edge
  · have := mark.1; omega
  · exact ⟨⟨there,other,.inr ⟨here,live,upper,lower,swap_touch contact⟩⟩,right,left⟩

theorem leaf_edges_spec (ordered : lo ≤ hi) (short : hi-lo ≤ 1) (src dst : Nat) :
    let width := stmt.words.size
    let links := maskedEdges stmt rail (stmt.pts.map (admissible stmt rail)) lo hi mask
    relation links.toList src dst ↔ src < 2*width+2 ∧ dst < 2*width+2 ∧ src ≤ dst ∧
      masked stmt rail lo hi mask (slotCode width lo hi src) (slotCode width lo hi dst) := by
  let width := stmt.words.size
  let boxes := leafBoxes stmt rail lo hi mask
  let live := liveSlots width mask boxes
  let slotsAt := slotCode width lo hi

  have cell (pos) (mem : pos ∈ live) :
      pos < 2*width ∧ Here width lo hi (slotsAt pos) ∧ liveND (block stmt rail (slotsAt pos)) ∧
      keeps width mask (slotsAt pos) := by
    obtain ⟨bound,valid⟩ := (leaf_live_iff ordered).mp mem
    exact ⟨bound,(slot_block bound ordered).1,valid⟩
  have top (pos) (bound : pos < 2*width+2) (here : Here width lo hi (slotsAt pos)) :
      pos < 2*width := by
    have positive := here.1
    apply Classical.byContradiction
    intro outside
    unfold slotsAt at positive
    rw [slot_pin lo hi (by omega)] at positive
    omega
  dsimp only [maskedEdges,relation,List.toList_toArray]
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨pos,mem,edge⟩
    obtain ⟨bound,here,valid,keep⟩ := cell pos mem
    simp only [List.mem_append,List.mem_singleton,List.mem_map,Prod.mk.injEq] at edge
    rcases edge with (⟨rfl,rfl⟩|⟨other,prior,rfl,rfl⟩)|⟨pin,pinned,rfl,rfl⟩
    · exact ⟨by omega,by omega,Nat.le_refl _,⟨here,valid,.inr
        ⟨here,valid,by omega,by omega,live_self_touch _ valid⟩⟩,keep,keep⟩
    · obtain ⟨earlier,test⟩ := List.mem_filter.mp prior
      obtain ⟨otherBound,there,also,kept⟩ := cell other earlier
      simp only [Bool.and_eq_true,decide_eq_true_eq,leaf_box_eq ordered earlier,
        leaf_box_eq ordered mem] at test
      have rangeL := there.2.2
      have rangeR := here.2.2
      dsimp only [slotsAt,width] at rangeL rangeR
      exact ⟨by omega,by omega,by omega,⟨there,also,.inr
        ⟨here,valid,by omega,by omega,(touch_spec _ _ _).mpr test.2⟩⟩,kept,keep⟩
    · have mark := (leaf_pins_iff ordered mem pin).mp pinned
      have limit := mark.1
      rw [slot_pin lo hi (show 2*width ≤ 2*width+pin by omega),Nat.add_sub_cancel_left]
      exact ⟨by omega,by omega,by omega,⟨here,valid,.inl mark⟩,keep,.inl limit⟩
  · rintro ⟨hs,hd,le,⟨here,valid,edge⟩,keep,kept⟩
    have bs := top src hs here
    have active : src ∈ live := (leaf_live_iff ordered).mpr ⟨bs,valid,keep⟩
    rcases edge with mark|⟨there,also,_,_,contact⟩
    · have last : 2*width ≤ dst := by
        apply Classical.byContradiction
        intro outside
        have cellOnly := (slot_block (show dst < 2*width by omega) ordered).1.1
        have pinOnly := mark.1
        exact Nat.not_lt.mpr cellOnly pinOnly
      refine ⟨src,active,List.mem_append_right _ (List.mem_map.mpr
        ⟨slotsAt dst,(leaf_pins_iff ordered active _).mpr mark,?_⟩)⟩
      unfold slotsAt
      rw [slot_pin lo hi last,Nat.add_sub_of_le last]
    · have bd := top dst hd there
      have other : dst ∈ live := (leaf_live_iff ordered).mpr ⟨bd,also,kept⟩
      refine ⟨dst,other,List.mem_append_left _ ?_⟩
      by_cases eq : src = dst
      · exact List.mem_append_left _ (by simp [eq])
      · refine List.mem_append_right _ (List.mem_map.mpr ⟨src,List.mem_filter.mpr ⟨active,?_⟩,rfl⟩)
        simp only [Bool.and_eq_true,decide_eq_true_eq,leaf_box_eq ordered active,leaf_box_eq ordered other]
        exact ⟨by omega,(touch_spec _ _ _).mp contact⟩
theorem leaf_simulation (ordered : lo ≤ hi) (short : hi-lo ≤ 1) :
    Simulation (2*stmt.words.size+2) (slotCode stmt.words.size lo hi)
      (relation (maskedEdges stmt rail (stmt.pts.map (admissible stmt rail)) lo hi mask).toList)
      (masked stmt rail lo hi mask) := by
  have edges := leaf_edges_spec (stmt:=stmt) (rail:=rail) (mask:=mask) ordered short
  constructor
  · intro src dst edge
    obtain ⟨hs,hd,_,global⟩ := (edges src dst).mp edge
    exact ⟨hs,hd,⟨_,.inl global⟩,.edge global⟩
  · intro src dst edge
    refine ⟨leaf_slot_range short (show incident (masked stmt rail lo hi mask) src from ⟨dst,.inl edge⟩),
      leaf_slot_range short (show incident (masked stmt rail lo hi mask) dst from ⟨src,.inr edge⟩),?_⟩
    rintro left hl right hr rfl rfl
    by_cases order : left ≤ right
    · have link := (edges left right).mpr ⟨hl,hr,order,edge⟩
      exact ⟨⟨right,.inl link⟩,.edge link⟩
    · have bound : right < 2*stmt.words.size := by
        have source := edge.1.1.1
        by_cases cell : left < 2*stmt.words.size
        · omega
        rw [slot_pin lo hi (by omega)] at source
        omega
      have link := (edges right left).mpr ⟨hr,hl,by omega,masked_symm (slot_block bound ordered).1.1 edge⟩
      exact ⟨⟨right,.inr link⟩,.symm (.edge link)⟩

def leafSummary (stmt : Stmt) (links : Array Edge) :=
  let size := 2*stmt.words.size+2
  fastSummarize size (Array.range size) links 0

theorem summary_leaf (ordered : lo ≤ hi) (short : hi-lo ≤ 1) :
    EntryExact stmt rail lo hi mask
      (leafSummary stmt (maskedEdges stmt rail (stmt.pts.map (admissible stmt rail)) lo hi mask)) := by
  have sim := leaf_simulation (stmt:=stmt) (rail:=rail) (mask:=mask) ordered short
  have exactFrame := mask_leaf stmt rail mask short
  simp only [leafSummary,fastSummarize_eq]
  exact ⟨_,exactFrame,all_visible_summary sim 0,
    view_restrict (summarize_view 0 sim (by simp) (identity_layout _ _ _)) exactFrame.1⟩
end RN
