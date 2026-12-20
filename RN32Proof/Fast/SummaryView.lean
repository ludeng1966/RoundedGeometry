import RN32Proof.Fast.PortSimulation
namespace RN

theorem answer_finish {width : Nat} {lo hi : Int} {part : Summary} {frame : Frame}
    (view : PortView width lo hi part (relation frame.es))
    (covered : ∀ vertex, incident (relation frame.es) vertex → Port width lo hi vertex)
    (closed : part.closed = frame.closed) : answer width part = finish frame := by
  let graph := relation frame.es
  let slotsAt := slotCode width lo hi
  let chosen := (List.range (2*width+2)).filter fun (idx : Nat) => part.ports[idx]! == (idx : Int)
  have member (idx) : idx ∈ chosen ↔ idx < 2*width+2 ∧ part.ports[idx]! = (idx : Int) := by
    simp [chosen]
  have representatives : Basis graph (incident graph) (chosen.map slotsAt) := by
    constructor
    · intro vertex mem
      obtain ⟨idx,hi,rfl⟩ := List.mem_map.mp mem
      obtain ⟨bound,eq⟩ := (member idx).mp hi
      exact (view.active idx bound).mp (by omega)
    · have nd : chosen.Nodup := List.Pairwise.filter _ List.nodup_range
      rw [List.pairwise_map]
      apply nd.imp_of_mem
      intro left right hl hr ne path
      obtain ⟨bl,el⟩ := (member left).mp hl
      obtain ⟨br,er⟩ := (member right).mp hr
      have eq := view.same left bl right br (by omega) path
      exact ne (by omega)
    · intro vertex live
      obtain ⟨idx,bound,rfl⟩ := (slotCode_range _ _ _ _).mp (covered vertex live)
      have active := (view.active idx bound).mpr live
      obtain ⟨limit,path⟩ := view.target idx bound active
      have eq := view.same idx bound _ limit active path
      exact ⟨_,List.mem_map_of_mem ((member _).mpr ⟨limit,eq.symm.trans
        (Int.toNat_of_nonneg active).symm⟩),path⟩
  have roots : Basis graph (incident graph) (vanished frame.es []) := by
    have eq : hidden graph (· ∈ ([] : List Nat)) = incident graph := by funext idx; simp [hidden]
    rw [← eq]
    exact vanished_basis _ _
  have pin0 : slotsAt (2*width) = 0 := by
    simp [slotsAt,slotCode,show ¬2*width < width by omega]
  have pin1 : slotsAt (2*width+1) = 1 := by
    simp [slotsAt,slotCode,show ¬2*width+1 < width by omega,show ¬2*width+1 < 2*width by omega]
  apply Prod.ext
  · have count := basis_unique representatives roots
    rw [List.length_map] at count
    unfold answer finish
    dsimp only
    rw [closed,← Array.length_toList,Array.toList_filter,Array.toList_range]
    exact congrArg (frame.closed + ·) count
  · apply Bool.eq_iff_iff.mpr
    simp only [answer,finish,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,
      List.contains_iff_mem,vertex_iff,color_exact,reach_walk]
    conv => rhs; rw [← pin0,← pin1]
    have bl : 2*width < 2*width+2 := by omega
    have br : 2*width+1 < 2*width+2 := by omega
    constructor
    · rintro ⟨active,eq⟩
      have right : 0 ≤ part.ports[2*width+1]! := eq ▸ active
      have path := (view.target _ bl active).2
      rw [eq] at path
      exact ⟨⟨(view.active _ bl).mp active,(view.active _ br).mp right⟩,
        path.trans (view.target _ br right).2.symm⟩
    · rintro ⟨⟨live,_⟩,path⟩
      have active := (view.active _ bl).mpr live
      exact ⟨active,view.same _ bl _ br active path⟩

theorem summary_finish {width : Nat} {lo hi : Int} {part : Summary} {graph : Graph}
    (sound : SummaryExact graph width lo hi part) :
    ∃ frame : Frame, Exact graph (Port width lo hi) frame ∧ answer width part = finish frame := by
  obtain ⟨frame,valid,closed,view⟩ := sound
  exact ⟨frame,valid,answer_finish view (fun idx live => ((valid.1.1 idx).mp live).2) closed⟩

def seamCode (width : Nat) (lo mid hi : Int) (idx : Nat) :=
  if idx < width then code width lo idx else slotCode width mid hi (idx-width)

theorem seam_code_inj {width : Nat} {lo mid hi : Int} (left : lo < mid) (right : mid < hi)
    {src dst : Nat} (hs : src < 3*width+2) (hd : dst < 3*width+2)
    (same : seamCode width lo mid hi src = seamCode width lo mid hi dst) : src = dst := by
  let inverse := fun vertex =>
    if vertex < 2 then 3*width+vertex else
    if layer width vertex = lo then wordAt width vertex else
    if layer width vertex = mid then width + wordAt width vertex else 2*width + wordAt width vertex
  have inv (idx) (bound : idx < 3*width+2) : inverse (seamCode width lo mid hi idx) = idx := by
    have atCode (pos : Int) (word) (hw : word < width) :
        inverse (code width pos word) =
        if pos = lo then word else if pos = mid then width+word else 2*width+word := by
      obtain ⟨height,col⟩ := decode width pos word (by omega)
      simp [inverse,height,col,show ¬code width pos word < 2 by unfold code; omega]
    unfold seamCode
    split
    · rw [atCode _ _ (by omega),ite_eq_left rfl]
    unfold slotCode
    split
    · rw [atCode _ _ (by omega),ite_eq_right (by omega),ite_eq_left rfl]; omega
    split
    · rw [atCode _ _ (by omega),ite_eq_right (by omega),ite_eq_right (by omega)]; omega
    unfold inverse
    rw [ite_eq_left (by omega)]; omega
  exact (inv src hs).symm.trans ((congrArg inverse same).trans (inv dst hd))

theorem seam_layout (width : Nat) (lo mid hi : Int) (idx : Nat) (bound : idx < 2*width+2) :
    (leftSlot width idx < 3*width+2 ∧
      seamCode width lo mid hi (leftSlot width idx) = slotCode width lo mid idx) ∧
    (rightSlot width idx < 3*width+2 ∧
      seamCode width lo mid hi (rightSlot width idx) = slotCode width mid hi idx) ∧
    ((exposed width)[idx]! < 3*width+2 ∧
      seamCode width lo mid hi (exposed width)[idx]! = slotCode width lo hi idx) := by
  have atOut : (exposed width)[idx]! = if idx < width then idx else idx+width := by
    unfold exposed
    rw [getElem!_pos _ _ (by simp [bound]),Array.getElem_map,Array.getElem_range]
  rw [atOut]
  have shift (pos : Nat) : seamCode width lo mid hi (pos+width) = slotCode width mid hi pos := by
    simp [seamCode,show ¬pos+width < width by omega]
  refine ⟨⟨by unfold leftSlot; split <;> omega,?_⟩,⟨by unfold rightSlot; omega,shift _⟩,⟨?_,?_⟩⟩
  · unfold leftSlot
    split
    · unfold seamCode slotCode
      split
      · rfl
      · rw [ite_eq_left (by omega)]
    · rw [shift]
      simp [slotCode,show ¬idx < width by omega,show ¬idx < 2*width by omega]
  · split <;> omega
  · split
    · rename_i low
      simp [seamCode,slotCode,low]
    · rename_i high
      simp [shift,slotCode,high]

theorem sim_join {width : Nat} {lo mid hi : Int} {lhs rhs : Summary} {first second : Frame}
    {leftGraph rightGraph : Graph} (lower : lo < mid) (upper : mid < hi)
    (leftValid : Exact leftGraph (Port width lo mid) first)
    (rightValid : Exact rightGraph (Port width mid hi) second)
    (leftView : PortView width lo mid lhs (relation first.es))
    (rightView : PortView width mid hi rhs (relation second.es)) :
    Simulation (3*width+2) (seamCode width lo mid hi)
      (relation (seamEdges width lhs rhs).toList) (relation (first.es ++ second.es)) := by
  have full {start stop : Int} {embed : Nat → Nat}
      (fit : ∀ idx < 2*width+2, embed idx < 3*width+2 ∧
        seamCode width lo mid hi (embed idx) = slotCode width start stop idx)
      (idx) (bound : idx < 3*width+2)
      (port : Port width start stop (seamCode width lo mid hi idx)) :
      ∃ pos < 2*width+2, embed pos = idx := by
    obtain ⟨pos,limit,eq⟩ := (slotCode_range _ _ _ _).mp port
    exact ⟨pos,limit,seam_code_inj lower upper (fit pos limit).1 bound ((fit pos limit).2.trans eq)⟩
  have cat (first second : List Edge) :
      relation (first ++ second) = unionG (relation first) (relation second) := by
    funext src dst; simp [relation,unionG]
  simp only [seamEdges,List.toList_toArray,cat]
  have fitL := fun idx bound => (seam_layout width lo mid hi idx bound).1
  have fitR := fun idx bound => (seam_layout width lo mid hi idx bound).2.1
  exact sim_union (view_links leftView (fun _ live => ((leftValid.1.1 _).mp live).2) fitL (full fitL))
    (view_links rightView (fun _ live => ((rightValid.1.1 _).mp live).2) fitR (full fitR))

end RN
