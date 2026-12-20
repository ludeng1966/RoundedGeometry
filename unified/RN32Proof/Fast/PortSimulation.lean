import RN32Proof.Bridge
import RN32Proof.Fast.FastMonoid
namespace RN

def slotCode (width : Nat) (lo hi : Int) (idx : Nat) :=
  if idx < width then code width lo idx else
  if idx < 2*width then code width hi (idx-width) else idx-2*width

theorem slotCode_range (width : Nat) (lo hi : Int) (vertex : Nat) :
    Port width lo hi vertex ↔ ∃ idx < 2*width+2, slotCode width lo hi idx = vertex := by
  constructor
  · intro port
    by_cases pin : vertex < 2
    · exact ⟨2*width+vertex,by omega,by simp [slotCode,show ¬2*width+vertex < width by omega,
        show ¬2*width+vertex < 2*width by omega]⟩
    obtain ⟨bound,side⟩ := port.resolve_left pin
    have eq := recode width vertex (by omega)
    rcases side with left|right
    · rw [left] at eq
      exact ⟨wordAt width vertex,by omega,by simpa [slotCode,bound] using eq⟩
    · rw [right] at eq
      refine ⟨width+wordAt width vertex,by omega,?_⟩
      simpa [slotCode,show width+wordAt width vertex < 2*width by omega,
        show ¬width+wordAt width vertex < width by omega] using eq
  · rintro ⟨idx,bound,rfl⟩
    unfold slotCode
    split
    · have eq := decode width lo idx (by omega)
      exact .inr ⟨by omega,.inl eq.1⟩
    split
    · have eq := decode width hi (idx-width) (by omega)
      exact .inr ⟨by omega,.inr eq.1⟩
    exact .inl (by omega)

structure Simulation (size : Nat) (decodeAt : Nat → Nat) (small big : Graph) : Prop where
  send : ∀ src dst, small src dst → src < size ∧ dst < size ∧
    incident big (decodeAt src) ∧ Walk big (decodeAt src) (decodeAt dst)
  lift : ∀ src dst, big src dst →
    (∃ idx < size, decodeAt idx = src) ∧ (∃ idx < size, decodeAt idx = dst) ∧
    ∀ left < size, ∀ right < size, decodeAt left = src → decodeAt right = dst →
      incident small left ∧ Walk small left right

section
variable {size : Nat} {decodeAt : Nat → Nat} {small big : Graph}
variable (sim : Simulation size decodeAt small big)
include sim

theorem sim_send {idx : Nat} (active : incident small idx) :
    idx < size ∧ incident big (decodeAt idx) := by
  rcases active with ⟨other,edge|edge⟩
  · obtain ⟨bound,_,live,_⟩ := sim.send _ _ edge
    exact ⟨bound,live⟩
  · obtain ⟨_,bound,live,path⟩ := sim.send _ _ edge
    exact ⟨bound,(walk_incident path).mp live⟩

theorem sim_fiber {vertex : Nat} (live : incident big vertex) :
    (∃ idx < size, decodeAt idx = vertex) ∧
    ∀ left < size, ∀ right < size, decodeAt left = vertex → decodeAt right = vertex →
      incident small left ∧ Walk small left right := by
  rcases live with ⟨other,edge|edge⟩
  · obtain ⟨someLeft,⟨idx,bound,eq⟩,back⟩ := sim.lift _ _ edge
    refine ⟨someLeft,fun left hl right hr el er => ?_⟩
    obtain ⟨active,path⟩ := back left hl idx bound el eq
    exact ⟨active,path.trans (back right hr idx bound er eq).2.symm⟩
  · obtain ⟨⟨idx,bound,eq⟩,someRight,back⟩ := sim.lift _ _ edge
    refine ⟨someRight,fun left hl right hr el er => ?_⟩
    obtain ⟨active,path⟩ := back idx bound left hl eq el
    exact ⟨(walk_incident path).mp active,path.symm.trans (back idx bound right hr eq er).2⟩

theorem sim_incident {idx : Nat} (bound : idx < size) :
    incident small idx ↔ incident big (decodeAt idx) :=
  ⟨fun live => (sim_send sim live).2,
    fun live => ((sim_fiber sim live).2 idx bound idx bound rfl rfl).1⟩

theorem sim_walk {src dst : Nat} (path : Walk small src dst) :
    Walk big (decodeAt src) (decodeAt dst) := by
  induction path with
  | refl => exact .refl _
  | edge edge => exact (sim.send _ _ edge).2.2.2
  | symm _ step => exact step.symm
  | trans _ _ left right => exact left.trans right

theorem sim_lift {src dst : Nat} (path : Walk big src dst) (active : incident big src) :
    ∀ left < size, ∀ right < size, decodeAt left = src → decodeAt right = dst →
      Walk small left right := by
  induction path with
  | refl => exact fun left hl right hr el er => ((sim_fiber sim active).2 left hl right hr el er).2
  | edge edge => exact fun left hl right hr el er => ((sim.lift _ _ edge).2.2 left hl right hr el er).2
  | symm path step =>
    exact fun left hl right hr el er =>
      (step ((walk_incident path).mpr active) right hr left hl er el).symm
  | trans path _ first second =>
    have mid := (walk_incident path).mp active
    obtain ⟨idx,bound,eq⟩ := (sim_fiber sim mid).1
    exact fun left hl right hr el er =>
      (first active left hl idx bound el eq).trans (second mid idx bound right hr eq er)

theorem sim_union {otherSmall otherBig : Graph} (other : Simulation size decodeAt otherSmall otherBig) :
    Simulation size decodeAt (unionG small otherSmall) (unionG big otherBig) := by
  have inject {source target : Graph} (incl : ∀ src dst, source src dst → target src dst)
      {src dst} (live : incident source src) (path : Walk source src dst) :
      incident target src ∧ Walk target src dst := by
    obtain ⟨other,edge⟩ := live
    exact ⟨⟨other,edge.imp (incl _ _) (incl _ _)⟩,walk_imp path fun _ _ edge => .edge (incl _ _ edge)⟩
  constructor
  · rintro src dst (edge|edge)
    · obtain ⟨hl,hr,live,path⟩ := sim.send _ _ edge
      exact ⟨hl,hr,inject (fun _ _ => Or.inl) live path⟩
    · obtain ⟨hl,hr,live,path⟩ := other.send _ _ edge
      exact ⟨hl,hr,inject (fun _ _ => Or.inr) live path⟩
  · rintro src dst (edge|edge)
    · obtain ⟨lhs,rhs,back⟩ := sim.lift _ _ edge
      refine ⟨lhs,rhs,fun left hl right hr el er => ?_⟩
      exact (back left hl right hr el er).elim (inject (fun _ _ => Or.inl))
    · obtain ⟨lhs,rhs,back⟩ := other.lift _ _ edge
      refine ⟨lhs,rhs,fun left hl right hr el er => ?_⟩
      exact (back left hl right hr el er).elim (inject (fun _ _ => Or.inr))

theorem sim_hidden_count (out : List Nat) (outside : Region)
    (bounded : ∀ idx ∈ out, idx < size)
    (rangeEq : ∀ vertex, outside vertex ↔ ∃ idx ∈ out, decodeAt idx = vertex)
    {localBasis globalBasis : List Nat}
    (lhs : Basis small (hidden small (· ∈ out)) localBasis)
    (rhs : Basis big (hidden big outside) globalBasis) :
    localBasis.length = globalBasis.length := by
  have live (idx) (mem : idx ∈ localBasis) := sim_send sim (lhs.valid idx mem).1
  have transferred : Basis big (hidden big outside) (localBasis.map decodeAt) := by
    constructor
    · intro vertex mem
      obtain ⟨idx,member,rfl⟩ := List.mem_map.mp mem
      obtain ⟨bound,active⟩ := live idx member
      refine ⟨active,fun other port path => ?_⟩
      obtain ⟨last,exposedLast,eq⟩ := (rangeEq other).mp port
      exact (lhs.valid idx member).2 last exposedLast
        (sim_lift sim path active idx bound last (bounded _ exposedLast) rfl eq)
    · rw [List.pairwise_map]
      apply lhs.separate.imp_of_mem
      intro left right hl hr separate path
      exact separate (sim_lift sim path (live left hl).2 left (live left hl).1 right
        (live right hr).1 rfl rfl)
    · rintro vertex ⟨active,noPath⟩
      obtain ⟨idx,bound,rfl⟩ := (sim_fiber sim active).1
      have sealed : hidden small (· ∈ out) idx :=
        ⟨(sim_incident sim bound).mpr active,fun last mem path =>
          noPath _ ((rangeEq _).mpr ⟨last,mem,rfl⟩) (sim_walk sim path)⟩
      obtain ⟨rep,member,path⟩ := lhs.cover idx sealed
      exact ⟨_,List.mem_map_of_mem member,sim_walk sim path⟩
  simpa using basis_unique transferred rhs
end

structure PortView (width : Nat) (lo hi : Int) (part : Summary) (graph : Graph) : Prop where
  length : part.ports.size = 2*width+2
  active : ∀ idx < 2*width+2, 0 ≤ part.ports[idx]! ↔ incident graph (slotCode width lo hi idx)
  target : ∀ idx < 2*width+2, 0 ≤ part.ports[idx]! → part.ports[idx]!.toNat < 2*width+2 ∧
    Walk graph (slotCode width lo hi idx) (slotCode width lo hi part.ports[idx]!.toNat)
  same : ∀ left < 2*width+2, ∀ right < 2*width+2, 0 ≤ part.ports[left]! →
    Walk graph (slotCode width lo hi left) (slotCode width lo hi right) →
      part.ports[left]! = part.ports[right]!

def SummaryExact (graph : Graph) (width : Nat) (lo hi : Int) (part : Summary) : Prop :=
  ∃ frame : Frame, Exact graph (Port width lo hi) frame ∧ part.closed = frame.closed ∧
    PortView width lo hi part (relation frame.es)

theorem view_restrict {width : Nat} {lo hi : Int} {part : Summary} {big small : Graph}
    (view : PortView width lo hi part big) (trace : Trace big (Port width lo hi) small) :
    PortView width lo hi part small := by
  have port (idx) (bound : idx < 2*width+2) : Port width lo hi (slotCode width lo hi idx) :=
    (slotCode_range _ _ _ _).mpr ⟨idx,bound,rfl⟩
  refine ⟨view.length,fun idx bound => ?_,fun idx bound active => ?_,
    fun left hl right hr active path => ?_⟩
  · rw [view.active idx bound,trace.1,and_iff_left (port idx bound)]
  · obtain ⟨limit,path⟩ := view.target idx bound active
    exact ⟨limit,(trace.2 _ _ (port _ bound) (port _ limit)).mpr path⟩
  · exact view.same left hl right hr active ((trace.2 _ _ (port _ hl) (port _ hr)).mp path)

theorem summarize_view {size width : Nat} {lo hi : Int} {out : Array Nat} {edges : Array Edge}
    {decodeAt : Nat → Nat} {big : Graph} (base : Nat)
    (sim : Simulation size decodeAt (relation edges.toList) big)
    (len : out.size = 2*width+2)
    (layout : ∀ idx < 2*width+2, out[idx]! < size ∧ decodeAt out[idx]! = slotCode width lo hi idx) :
    PortView width lo hi (summarize size out edges base) big := by
  let part := summarize size out edges base
  let links := edges.toList
  have port (idx) (bound : idx < 2*width+2) : out[idx]! ∈ out.toList := by
    rw [getElem!_pos _ _ (by omega)]
    simp
  have eq (idx) (bound : idx < 2*width+2) :
      part.ports[idx]! = label links out.toList out[idx]! := by
    unfold part summarize
    dsimp only
    rw [getElem!_pos _ _ (by simp [len,bound]),Array.getElem_map,getElem!_pos out idx (by omega)]
  have live (idx) (bound : idx < 2*width+2) :
      0 ≤ part.ports[idx]! ↔ out[idx]! ∈ vertices links := by
    rw [eq idx bound,label_eq]
    split
    · rename_i mem
      exact iff_of_true (Int.natCast_nonneg _) mem
    · rename_i miss
      exact iff_of_false (by decide) miss
  refine ⟨by simp [summarize,len],?_,?_,?_⟩
  · intro idx bound
    rw [live idx bound,vertex_iff,sim_incident sim (layout idx bound).1,(layout idx bound).2]
  · intro idx bound active
    obtain ⟨rep,hrep,labelRep,path,_⟩ :=
      minimal_port links out.toList _ ((live idx bound).mp active) (port idx bound)
    have limit : rep < 2*width+2 := by simpa [len] using hrep
    have target : part.ports[idx]!.toNat = rep := by simp [eq idx bound,labelRep]
    change part.ports[idx]!.toNat < _ ∧ Walk big _ (slotCode _ _ _ part.ports[idx]!.toNat)
    rw [target,← (layout idx bound).2,← (layout rep limit).2]
    refine ⟨limit,sim_walk sim ?_⟩
    rw [getElem!_pos out rep (by omega)]
    simpa using path
  · intro left hl right hr active path
    have inc := (live left hl).mp active
    have bigLive := (sim_send sim ((vertex_iff _ _).mp inc)).2
    rw [(layout left hl).2] at bigLive
    have smallPath := sim_lift sim path bigLive _ (layout left hl).1 _ (layout right hr).1
      (layout left hl).2 (layout right hr).2
    have incR := (vertex_iff _ _).mpr ((walk_incident smallPath).mp ((vertex_iff _ _).mp inc))
    rw [eq left hl,eq right hr]
    exact (label_exact _ _ _ _ inc incR (port left hl) (port right hr)).mpr smallPath

theorem all_visible_summary {size : Nat} {edges : Array Edge} {decodeAt : Nat → Nat}
    {big : Graph} (sim : Simulation size decodeAt (relation edges.toList) big) (base : Nat) :
    (summarize size (Array.range size) edges base).closed = base := by
  have none : Basis (relation edges.toList)
      (hidden (relation edges.toList) (· ∈ (Array.range size).toList)) [] := by
    refine ⟨by simp,by simp,?_⟩
    rintro idx ⟨active,hiddenIdx⟩
    exact False.elim (hiddenIdx idx (by simpa using (sim_send sim active).1) (.refl _))
  have eq := basis_unique (vanished_basis _ _) none
  simp only [summarize,eq,List.length_nil,Nat.add_zero]

theorem view_links {width size : Nat} {lo hi : Int} {part : Summary} {graph : Graph}
    {embed decodeAt : Nat → Nat} (view : PortView width lo hi part graph)
    (supported : ∀ vertex, incident graph vertex → Port width lo hi vertex)
    (fit : ∀ idx < 2*width+2, embed idx < size ∧ decodeAt (embed idx) = slotCode width lo hi idx)
    (full : ∀ idx < size, Port width lo hi (decodeAt idx) → ∃ pos < 2*width+2, embed pos = idx) :
    Simulation size decodeAt (relation (portLinks (2*width+2) part embed)) graph := by
  have star (idx) (bound : idx < 2*width+2) (live : 0 ≤ part.ports[idx]!) :
      relation (portLinks (2*width+2) part embed) (embed idx) (embed part.ports[idx]!.toNat) :=
    List.mem_map.mpr ⟨idx,List.mem_filter.mpr ⟨List.mem_range.mpr bound,decide_eq_true live⟩,rfl⟩
  have someSlot (vertex) (live : incident graph vertex) : ∃ idx < size, decodeAt idx = vertex := by
    obtain ⟨pos,bound,rfl⟩ := (slotCode_range _ _ _ _).mp (supported _ live)
    exact ⟨_,fit pos bound⟩
  constructor
  · intro src dst edge
    obtain ⟨idx,mem,eq⟩ := List.mem_map.mp edge
    obtain ⟨hrange,enabled⟩ := List.mem_filter.mp mem
    have bound := List.mem_range.mp hrange
    have active := of_decide_eq_true enabled
    obtain ⟨limit,path⟩ := view.target idx bound active
    cases eq
    rw [(fit idx bound).2,(fit _ limit).2]
    exact ⟨(fit idx bound).1,(fit _ limit).1,(view.active idx bound).mp active,path⟩
  · intro src dst edge
    have leftLive : incident graph src := ⟨dst,.inl edge⟩
    have rightLive : incident graph dst := ⟨src,.inr edge⟩
    refine ⟨someSlot src leftLive,someSlot dst rightLive,?_⟩
    rintro left hl right hr rfl rfl
    obtain ⟨idx,hi,rfl⟩ := full left hl (supported _ leftLive)
    obtain ⟨other,ho,rfl⟩ := full right hr (supported _ rightLive)
    rw [(fit _ hi).2,(fit _ ho).2] at edge
    have ap := (view.active idx hi).mpr ⟨_,.inl edge⟩
    have bp := (view.active other ho).mpr ⟨_,.inr edge⟩
    have first := star idx hi ap
    have second := star other ho bp
    refine ⟨⟨_,.inl first⟩,.trans (.edge first) (.symm (.edge ?_))⟩
    rw [view.same idx hi other ho ap (.edge edge)]
    exact second
end RN
