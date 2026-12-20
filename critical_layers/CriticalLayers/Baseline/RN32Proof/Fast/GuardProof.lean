import RN32Proof.Fast.SummaryOps
namespace RN

theorem axis_member {axis dim : Nat} :
    axis ∈ (List.range dim).drop 1 ↔ axis < dim ∧ axis ≠ 0 := by
  rw [List.range_eq_range',List.drop_range',List.mem_range']
  constructor
  · rintro ⟨idx,bound,eq⟩; omega
  · intro valid; exact ⟨axis-1,by omega,by omega⟩

theorem span_live {stmt : Stmt} {rail : Bool} (nonempty : emptyBox stmt rail = false)
    {axis : Nat} (bound : axis < stmt.axes.size) : (stmt.axes[axis]!.span rail).live := by
  have test := (Array.any_eq_false.mp nonempty) axis bound
  rw [getElem!_pos stmt.axes axis bound]
  simp only [Seg.live,decide_eq_true_eq] at *
  omega

theorem cutGrid_lookup {stmt : Stmt} {rail : Bool} {lo hi : Int} {word axis mask : Nat}
    (hw : word < stmt.words.size) (active : mask.testBit word)
    (hd : axis < stmt.axes.size) (pos : axis ≠ 0) :
    (cutGrid stmt rail lo hi mask)[word]![axis]! =
      (cut stmt rail axis word lo,cut stmt rail axis word hi) := by
  unfold cutGrid
  rw [getElem!_pos _ word (by simp [hw]),Array.getElem_map,Array.getElem_range,ite_eq_left active,
    getElem!_pos _ _ (by simp [hd]),Array.getElem_map,Array.getElem_range,ite_eq_right (by simpa using pos),
    gridCut_eq,gridCut_eq]

theorem rod_sound {stmt : Stmt} {rail : Bool} {lo hi : Int} {lhs rhs : Nat}
    (nonempty : emptyBox stmt rail = false) (pass : rodPass stmt rail lo hi lhs rhs) :
    AmalgOK stmt rail lo hi lhs rhs := by
  unfold rodPass at pass
  dsimp only at pass
  rw [List.all_eq_true] at pass
  constructor
  · intro word bound left right axis limit pos
    have test := pass word (List.mem_range.mpr bound)
    rw [ite_eq_left left,ite_eq_left right,List.all_eq_true] at test
    have ok := test axis (axis_member.mpr ⟨limit,pos⟩)
    have active : (lhs ||| rhs).testBit word := by simp [Nat.testBit_or,left]
    rw [cutGrid_lookup bound active limit pos] at ok
    simp only [sharedRod,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
    refine ⟨span_live nonempty limit,ok.1.1,?_⟩
    generalize cut stmt rail axis word lo = first at *
    generalize cut stmt rail axis word hi = second at *
    cases first; cases second; grind
  · intro word bound left notRight other limit right notLeft
    have test := pass word (List.mem_range.mpr bound)
    rw [ite_eq_left left,ite_eq_right notRight,List.all_eq_true] at test
    have ok := test other (by simp [limit,right,notLeft])
    obtain ⟨axis,mem,apart⟩ := List.any_eq_true.mp ok
    obtain ⟨hd,pos⟩ := axis_member.mp mem
    have bitL : (lhs ||| rhs).testBit word := by simp [Nat.testBit_or,left]
    have bitR : (lhs ||| rhs).testBit other := by simp [Nat.testBit_or,right]
    rw [cutGrid_lookup bound bitL hd pos,cutGrid_lookup limit bitR hd pos] at apart
    refine ⟨⟨axis,hd⟩,pos,span_live nonempty hd,?_⟩
    simpa only [apartCuts,Bool.or_eq_true,decide_eq_true_eq,or_assoc] using apart

def rodCheck (stmt : Stmt) (rail : Bool) (lo hi : Int) (lhs rhs : Nat)
    (nonempty : emptyBox stmt rail = false) : Parse (PLift (AmalgOK stmt rail lo hi lhs rhs)) := do
  let ⟨pass⟩ ← ensure (rodPass stmt rail lo hi lhs rhs = true) "separation"
  return ⟨rod_sound nonempty pass⟩

def checkEach {valid : Nat → Prop} (step : ∀ idx, Parse (PLift (valid idx))) :
    (indices : List Nat) → Parse (PLift (∀ idx ∈ indices, valid idx))
  | [] => pure ⟨by simp⟩
  | idx :: tail => do
    let ⟨head⟩ ← step idx
    let ⟨rest⟩ ← checkEach step tail
    return ⟨by intro other mem; rcases List.mem_cons.mp mem with rfl|later
               · exact head
               · exact rest other later⟩

def displacement (span : Seg) (lo period times start stop : Int) (many : 2 ≤ times) :
    Parse (PLift (EndD span lo period times start stop)) := do
  let step ← num
  let ⟨test⟩ ← ensure (0 ≤ step ∧ step%2 = 0 ∧ start-stop = times*step) "displacement"
  let ⟨strideOK⟩ ← ensure (step ≠ 0 → span.a < stop ∧ start < span.b ∧ bin (stop-1) = bin (start+1) ∧
    step*(q stop-q (stop-1)) = period*(q (lo+1)-q lo)) "stride"
  return ⟨by
    have eq : (start-stop)/times = step := by
      rw [test.2.2,Int.mul_ediv_cancel_left _ (by omega)]
    dsimp only [EndD]
    rw [eq]
    exact ⟨test.1,test.2.1,test.2.2,strideOK⟩⟩

def CutOK (span : Seg) (lo period times : Int) (table : CutGrid) (words : List Nat)
    (word axis : Nat) : Prop :=
  let ends := table[word]![axis]!
  EndD span lo period times ends.1.a ends.2.a ∧ EndD span lo period times ends.1.b ends.2.b ∧
    ∀ other ∈ words, SafeD ends.1 ends.2 table[other]![axis]!.1 table[other]![axis]!.2

def checkCut (span : Seg) (lo period times : Int) (many : 2 ≤ times)
    (table : CutGrid) (words : List Nat) (word axis : Nat) :
    Parse (PLift (CutOK span lo period times table words word axis)) := do
  let ends := table[word]![axis]!
  let ⟨low⟩ ← displacement span lo period times ends.1.a ends.2.a many
  let ⟨high⟩ ← displacement span lo period times ends.1.b ends.2.b many
  let ⟨pass⟩ ← ensure ((words.all fun other =>
    let pair := table[other]![axis]!
    directedGapD ends.1 ends.2 pair.1 pair.2) = true) "gap"
  return ⟨low,high,by
    intro other mem
    simpa only [directedGapD,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq,or_assoc,SafeD,ends]
      using (List.all_eq_true.mp pass other mem)⟩

def repeatCheck (stmt : Stmt) (rail : Bool) (mask : Nat) (lo hi period : Int)
    (nonempty : emptyBox stmt rail = false) :
    Parse (PLift (AppendOK stmt rail lo hi period ((hi-lo)/period) mask)) := do
  let ⟨periodOK⟩ ← ensure (0 < period ∧ period%2 = 0 ∧ (hi-lo)%period = 0 ∧ bin lo = bin hi) "period"
  let times := (hi-lo)/period
  let ⟨many⟩ ← ensure (2 ≤ times) "copies"
  let ⟨noPins⟩ ← ensure (stmt.pins.all (fun pt => pt[0]! < lo || hi < pt[0]!) = true) "pin"
  let words := (List.range stmt.words.size).filter (mask.testBit ·)
  let axes := (List.range stmt.axes.size).drop 1
  let table := cutGrid stmt rail lo hi mask
  let ⟨checks⟩ ← checkEach (valid:=fun word => ∀ axis ∈ axes,
      CutOK (stmt.axes[axis]!.span rail) lo period times table words word axis)
    (fun word => checkEach (valid:=fun axis =>
      CutOK (stmt.axes[axis]!.span rail) lo period times table words word axis)
      (fun axis => checkCut (stmt.axes[axis]!.span rail) lo period times many table words word axis) axes)
    words
  return ⟨periodOK.1,periodOK.2.1,many,(Int.ediv_mul_cancel_of_emod_eq_zero periodOK.2.2.1).symm,
    periodOK.2.2.2,by
      intro idx bound
      rw [getElem!_pos stmt.pins idx bound]
      simpa only [Bool.or_eq_true,decide_eq_true_eq] using
        Array.all_eq_true_iff_forall_mem.mp noPins _ (Array.getElem_mem bound),by
      intro axis limit pos
      refine ⟨span_live nonempty limit,?_⟩
      intro word bound active
      have result := checks word (List.mem_filter.mpr ⟨List.mem_range.mpr bound,active⟩)
        axis (axis_member.mpr ⟨limit,pos⟩)
      dsimp only [CutOK,table] at result
      rw [cutGrid_lookup bound active limit pos] at result
      refine ⟨result.1,result.2.1,?_⟩
      intro other hr bit
      have gap := result.2.2 other (List.mem_filter.mpr ⟨List.mem_range.mpr hr,bit⟩)
      rw [cutGrid_lookup hr bit limit pos] at gap
      exact gap⟩
end RN
