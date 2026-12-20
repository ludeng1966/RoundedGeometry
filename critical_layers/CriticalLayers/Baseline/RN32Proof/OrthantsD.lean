import RN32Proof.Parsed
namespace RN
theorem covers_consD (axis : StarAxis) (axes : List StarAxis) (boxes : StarBoxes) :
    Covers (axis::axes) boxes ↔ ∀ rank ∈ axis.2.toList,
      Covers axes (boxes.filter fun box => box[axis.1]!.has rank) := by
  obtain ⟨idx,values⟩ := axis
  simp only [Covers,orthants,List.mem_flatMap,List.mem_map,List.mem_filter]
  constructor
  · intro h rank hr chamber hc
    obtain ⟨box,hb,ok⟩ := h _ ⟨rank,hr,chamber,hc,rfl⟩
    exact ⟨box,⟨hb,ok _ (.head _)⟩,fun item hi => ok item (.tail _ hi)⟩
  · rintro h _ ⟨rank,hr,chamber,hc,rfl⟩
    obtain ⟨box,⟨hb,ok⟩,rest⟩ := h _ hr _ hc
    exact ⟨box,hb,fun item hi => by rcases List.mem_cons.mp hi with rfl|hm; exact ok; exact rest _ hm⟩

theorem covers_permD {axes other : List StarAxis} (perm : axes.Perm other) (boxes : StarBoxes) :
    Covers axes boxes ↔ Covers other boxes := by
  induction perm generalizing boxes with
  | nil => rfl
  | cons axis _ ih => simp only [covers_consD,ih]
  | swap left right tail =>
    simp only [covers_consD,List.filter_filter]
    constructor <;> intro h rank hr value hv <;> simpa only [Bool.and_comm] using h value hv rank hr
  | trans _ _ ih₁ ih₂ => exact (ih₁ _).trans (ih₂ _)

theorem covers_moveD (before after : List StarAxis) (pivot : StarAxis) (boxes : StarBoxes) :
    Covers (before ++ pivot::after) boxes ↔ Covers (pivot::(before ++ after)) boxes :=
  covers_permD List.perm_middle boxes

theorem successors_allD (boxes : StarBoxes) (axis : StarAxis) (test : StarBoxes → Bool) :
    (successors boxes axis).all test = true ↔ ∀ rank ∈ axis.2.toList,
      test (boxes.filter fun box => box[axis.1]!.has rank) = true := by
  simp only [successors,List.all_eq_true,List.mem_eraseDups,List.forall_mem_map]

theorem equal_successorsD (boxes : StarBoxes) (idx : Nat) (left right : Int)
    (same : (boxes.filter fun box => box[idx]!.has left) = (boxes.filter fun box => box[idx]!.has right)) :
    successors boxes (idx,#[left,right]) = [boxes.filter fun box => box[idx]!.has left] := by
  simp [successors,same,List.eraseDups_cons]

theorem zero_pivotD (boxes : StarBoxes) (head : StarAxis) (tail : List StarAxis)
    (zero : pivotScore boxes (bestAxis boxes head tail) = 0) :
    ∀ box ∈ boxes, spansStar box (head::tail) = true := by
  intro box member
  apply List.all_eq_true.mpr
  intro axis mem
  have score := (bestAxis_spec boxes head tail).2 axis mem
  rw [zero] at score
  have none := List.countP_eq_zero.mp (Nat.eq_zero_of_le_zero score) box member
  simpa using none

theorem prefix_specD (axes : List StarAxis) (boxes : StarBoxes) :
    (∀ axis ∈ starPrefix axes, axis.2.toList ≠ []) ∧
    covers_hypercube (starPrefix axes) boxes = covers_hypercube axes boxes := by
  induction axes generalizing boxes with
  | nil => simp [starPrefix]
  | cons axis axes ih =>
    obtain ⟨idx,values⟩ := axis
    by_cases empty : values.toList = []
    · have nil : values = #[] := by simpa using empty
      subst values; simp [starPrefix,covers_hypercube]
    · have hn : values ≠ #[] := by simpa using empty
      have eq : starPrefix ((idx,values)::axes) = (idx,values)::starPrefix axes := by
        simp [starPrefix,hn]
      rw [eq]
      refine ⟨?_,by simp only [covers_hypercube,fun bs => (ih bs).2]⟩
      intro axis hm
      rcases List.mem_cons.mp hm with rfl|hm
      · exact empty
      · exact (ih boxes).1 _ hm

theorem pivotSteps_specD (fuel : Nat) (axes : List StarAxis) (boxes : StarBoxes)
    (len : axes.length = fuel) (ne : ∀ axis ∈ axes, axis.2.toList ≠ []) :
    pivotSteps fuel axes boxes = true ↔ Covers axes boxes := by
  induction fuel generalizing axes boxes with
  | zero =>
    have := List.eq_nil_of_length_eq_zero len
    subst axes; rw [← star_correct _ _ ne]; rfl
  | succ fuel ih =>
    cases axes with
    | nil => simp at len
    | cons head tail =>
      rw [pivotSteps]
      by_cases empty : boxes.isEmpty = true
      · rw [← star_correct _ _ ne]; cases head; simp [empty,covers_hypercube]
      by_cases early : boxes.any (fun box => spansStar box (head::tail)) = true
      · obtain ⟨box,hb,all⟩ := List.any_eq_true.mp early
        have result := (star_correct _ _ ne).mp (one_star _ _ box hb all)
        simp [empty,early,result]
      let best := bestAxis boxes head tail
      let rest := (head::tail).erase best
      have perm : (head::tail).Perm (best::rest) := List.perm_cons_erase (bestAxis_spec boxes head tail).1
      have shorter : rest.length = fuel := by have := perm.length_eq; simp_all only [List.length_cons]; omega
      have valid : ∀ axis ∈ rest, axis.2.toList ≠ [] := fun axis h =>
        ne axis (perm.mem_iff.mpr (.tail _ h))
      rw [covers_permD perm,covers_consD]
      simp only [Bool.eq_false_iff.mpr empty,Bool.eq_false_iff.mpr early,Bool.not_false,
        Bool.true_and,Bool.false_or,successors_allD]
      exact forall_congr' fun rank => forall_congr' fun _ => ih rest _ shorter valid

theorem covers_pivot_eq (axes : List StarAxis) (boxes : StarBoxes) :
    covers_pivot axes boxes = covers_hypercube axes boxes := by
  obtain ⟨ne,eq⟩ := prefix_specD axes boxes
  rw [← eq,Bool.eq_iff_iff,star_correct _ _ ne]
  exact pivotSteps_specD _ _ _ rfl ne

theorem covers_pivot_permD {axes other : List StarAxis} (perm : axes.Perm other)
    (ne : ∀ axis ∈ axes, axis.2.toList ≠ []) (boxes : StarBoxes) :
    covers_pivot axes boxes = covers_pivot other boxes := by
  have valid : ∀ axis ∈ other, axis.2.toList ≠ [] := fun axis h => ne _ (perm.mem_iff.mpr h)
  rw [covers_pivot_eq,covers_pivot_eq,Bool.eq_iff_iff,star_correct _ _ ne,star_correct _ _ valid]
  exact covers_permD perm boxes

public theorem boxBits_head (keep : Array Seg → Bool) (box : Array Seg) (tail : StarBoxes) :
    (boxBits keep (box::tail)).testBit 0 = keep box ∧
    boxBits keep (box::tail) / 2 = boxBits keep tail := by
  simp only [boxBits, Nat.testBit_zero]
  cases keep box <;> simp <;> omega

public theorem boxBits_bit (keep : Array Seg → Bool) (boxes : StarBoxes) (idx : Nat) :
    (boxBits keep boxes).testBit idx = (boxes[idx]?).any keep := by
  induction boxes generalizing idx with
  | nil => simp [boxBits]
  | cons box tail ih =>
    cases idx with
    | zero => exact (boxBits_head keep box tail).1
    | succ idx => rw [Nat.testBit_succ, (boxBits_head keep box tail).2, ih]; rfl

public theorem decode_filter (boxes : StarBoxes) (mask : Nat) (keep : Array Seg → Bool) :
    decodeMask boxes (mask &&& boxBits keep boxes) = (decodeMask boxes mask).filter keep := by
  induction boxes generalizing mask with
  | nil => rfl
  | cons box tail ih =>
    obtain ⟨low, high⟩ := boxBits_head keep box tail
    simp only [decodeMask, Nat.testBit_and, Nat.and_div_two, low, high, ih]
    cases mask.testBit 0 <;> cases keepBox : keep box <;> simp [keepBox]

public theorem decode_full (boxes : StarBoxes) :
    decodeMask boxes (2^boxes.length-1) = boxes := by
  induction boxes with
  | nil => rfl
  | cons box tail ih =>
    have pos := Nat.two_pow_pos tail.length
    have half : (2^(tail.length+1)-1)/2 = 2^tail.length-1 := by rw [Nat.two_pow_succ]; omega
    simp [decodeMask, half, ih]

public theorem decode_count (boxes : StarBoxes) (mask : Nat) (bound : mask < 2^boxes.length) :
    (decodeMask boxes mask).length = popcount mask ∧
    ((decodeMask boxes mask).isEmpty = true ↔ mask = 0) := by
  induction boxes generalizing mask with
  | nil =>
    have : mask = 0 := by simpa using bound
    subst mask; simp [decodeMask, popcount]
  | cons box tail ih =>
    rw [List.length_cons, Nat.two_pow_succ] at bound
    obtain ⟨len, empty⟩ := ih (mask/2) (by omega)
    rw [decodeMask, popcount]
    by_cases zero : mask = 0
    · subst mask; simp_all
    simp only [ite_eq_right zero, Nat.testBit_zero]
    split <;> simp_all <;> omega

public theorem full_bit (boxes : StarBoxes) (axis : StarAxis) (idx : Nat) :
    (compileAxis boxes axis).full.testBit idx =
      (boxes[idx]?).any (fun box => axis.2.all fun rank => box[axis.1]!.has rank) := by
  simp only [compileAxis, ← Array.all_toList]
  generalize axis.2.toList = ranks
  induction ranks with
  | nil =>
    simp only [List.map_nil, List.foldr_nil, Nat.testBit_two_pow_sub_one, List.all_nil]
    by_cases valid : idx < boxes.length
    · simp [valid]
    · simp [valid]
  | cons rank tail ih =>
    simp only [List.map_cons, List.foldr_cons, Nat.testBit_and, ih, allowMask, boxBits_bit]
    cases boxes[idx]? <;> simp

public theorem remaining_decoded (boxes : StarBoxes) (axes : List StarAxis) (mask : Nat) :
    decodeMask boxes (remainingFull (axes.map (compileAxis boxes)) mask) =
      (decodeMask boxes mask).filter (fun box => spansStar box axes) := by
  induction axes with
  | nil => exact (List.filter_eq_self.mpr (fun _ _ => rfl)).symm
  | cons axis tail ih =>
    have full : (compileAxis boxes axis).full =
        boxBits (fun box => axis.2.all fun rank => box[axis.1]!.has rank) boxes :=
      Nat.eq_of_testBit_eq fun idx => by rw [full_bit, boxBits_bit]
    rw [List.map_cons, show ∀ head rest, remainingFull (head::rest) mask =
        head.full &&& remainingFull rest mask from fun _ _ => rfl,
      full, Nat.and_comm, decode_filter, ih, List.filter_filter]
    simp [spansStar]


public theorem bits_partition (boxes : StarBoxes) (mask : Nat) (bound : mask < 2^boxes.length)
    (keep : Array Seg → Bool) :
    (mask &&& boxBits keep boxes) + (mask &&& boxBits (fun box => !keep box) boxes) = mask := by
  induction boxes generalizing mask with
  | nil =>
    have : mask = 0 := by simpa using bound
    simp [this]
  | cons box tail ih =>
    rw [List.length_cons, Nat.two_pow_succ] at bound
    have high := ih (mask/2) (by omega)
    rw [← (boxBits_head keep box tail).2,
        ← (boxBits_head (fun item => !keep item) box tail).2,
        ← Nat.and_div_two, ← Nat.and_div_two] at high
    have low (test : Array Seg → Bool) :
        (mask &&& boxBits test (box::tail)) % 2 = 1 ↔ mask % 2 = 1 ∧ test box := by
      rw [Nat.and_mod_two_eq_one, Nat.mod_two_eq_one_iff_testBit_zero (x := boxBits test (box::tail)),
        (boxBits_head test box tail).1]
    have left := low keep
    have right := low (fun item => !keep item)
    cases flag : keep box <;> simp only [flag, Bool.not_false, Bool.not_true,
      Bool.false_eq_true, and_false, and_true, iff_false] at left right <;> omega

public theorem maskScore_eq (boxes : StarBoxes) (mask : Nat) (bound : mask < 2^boxes.length)
    (axis : StarAxis) :
    maskScore mask (compileAxis boxes axis) = pivotScore (decodeMask boxes mask) axis := by
  let keep := fun box : Array Seg => axis.2.all fun rank => box[axis.1]!.has rank
  have full : (compileAxis boxes axis).full = boxBits keep boxes :=
    Nat.eq_of_testBit_eq fun idx => by rw [full_bit, boxBits_bit]
  have partition := bits_partition boxes mask bound keep
  have diff : mask - (mask &&& boxBits keep boxes) =
      mask &&& boxBits (fun box => !keep box) boxes := by omega
  rw [maskScore, full, diff, ← Nat.and_assoc, Nat.and_self,
    ← (decode_count boxes _ (Nat.lt_of_le_of_lt Nat.and_le_left bound)).1,
    decode_filter, pivotScore, List.countP_eq_length_filter]

public theorem pickMask_spec (boxes : StarBoxes) (mask : Nat) (head : StarAxis) (tail : List StarAxis) :
    ∃ pivot rest, (head::tail).Perm (pivot::rest) ∧
      pickMask mask (compileAxis boxes head) (tail.map (compileAxis boxes)) =
        (compileAxis boxes pivot, rest.map (compileAxis boxes)) := by
  induction tail generalizing head with
  | nil => exact ⟨head, [], .refl _, rfl⟩
  | cons next tail ih =>
    obtain ⟨pivot, rest, perm, eq⟩ := ih next
    rw [List.map_cons, pickMask, eq]
    dsimp only
    split
    · exact ⟨pivot, head::rest, (perm.cons head).trans (.swap _ _ _), rfl⟩
    · exact ⟨head, next::tail, .refl _, rfl⟩

public theorem remaining_nonzero (boxes : StarBoxes) (axes : List StarAxis) (mask : Nat)
    (bound : mask < 2^boxes.length) :
    remainingFull (axes.map (compileAxis boxes)) mask ≠ 0 ↔
      ∃ box ∈ decodeMask boxes mask, spansStar box axes := by
  have small : remainingFull (axes.map (compileAxis boxes)) mask < 2^boxes.length := by
    induction axes with
    | nil => exact bound
    | cons axis tail ih => exact Nat.lt_of_le_of_lt Nat.and_le_right ih
  rw [Ne, ← (decode_count boxes _ small).2, remaining_decoded]
  simp [List.isEmpty_iff, List.filter_eq_nil_iff]

public theorem maskSteps_spec (boxes : StarBoxes) (fuel : Nat) (axes : List StarAxis) (mask : Nat)
    (len : axes.length = fuel) (ne : ∀ entry ∈ axes, entry.2.toList ≠ [])
    (bound : mask < 2^boxes.length) :
    maskSteps fuel (axes.map (compileAxis boxes)) mask = true ↔ Covers axes (decodeMask boxes mask) := by
  induction fuel generalizing axes mask with
  | zero =>
    have := List.eq_nil_of_length_eq_zero len
    subst axes
    rw [← star_correct _ _ ne]
    simp [maskSteps, covers_hypercube, ← (decode_count boxes mask bound).2]
  | succ fuel ih =>
    cases axes with
    | nil => simp at len
    | cons head tail =>
      rw [List.map_cons, maskSteps, Bool.and_eq_true, bne_iff_ne, Bool.or_eq_true, bne_iff_ne,
        ← List.map_cons, remaining_nonzero boxes _ mask bound]
      by_cases empty : mask = 0
      · rw [← star_correct _ _ ne]
        have nil := (decode_count boxes mask bound).2.mpr empty
        subst mask
        cases head; simp [covers_hypercube, nil]
      by_cases early : ∃ box ∈ decodeMask boxes mask, spansStar box (head::tail)
      · obtain ⟨box, member, ok⟩ := early
        exact iff_of_true ⟨empty, .inl ⟨box, member, ok⟩⟩
          ((star_correct _ _ ne).mp (one_star _ _ box member ok))
      obtain ⟨pivot, rest, perm, eq⟩ := pickMask_spec boxes mask head tail
      have shorter : rest.length = fuel := by have := perm.length_eq; simp_all only [List.length_cons]; omega
      have valid : ∀ entry ∈ rest, entry.2.toList ≠ [] :=
        fun entry mem => ne entry (perm.mem_iff.mpr (.tail _ mem))
      rw [covers_permD perm, covers_consD]
      simp only [ne_eq, empty, not_false_eq_true, true_and, early, false_or, eq]
      simp only [List.all_eq_true, List.mem_eraseDups, List.forall_mem_map, compileAxis]
      refine forall_congr' fun rank => forall_congr' fun _ => ?_
      rw [ih rest _ shorter valid (Nat.lt_of_le_of_lt Nat.and_le_left bound), allowMask, decode_filter]

public theorem covers_bitmask_eq (axes : List StarAxis) (boxes : StarBoxes) :
    covers_bitmask axes boxes = covers_hypercube axes boxes := by
  obtain ⟨ne, eq⟩ := prefix_specD axes boxes
  have pos := Nat.two_pow_pos boxes.length
  rw [covers_bitmask, ← eq, Bool.eq_iff_iff, star_correct _ _ ne,
    maskSteps_spec boxes _ _ _ rfl ne (by omega), decode_full]

def LoopD {α : Type} (p : α → Bool) (xs : List α) : Option Bool × Unit :=
  Id.run (forIn xs (none,()) fun x _ =>
    if p x then pure (.done (some false,())) else pure (.yield (none,())))
theorem loopD_eq {α : Type} (p : α → Bool) (xs : List α) :
    LoopD p xs = if xs.any p then (some false,()) else (none,()) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    unfold LoopD at *
    rw [List.forIn_cons,List.any_cons]
    cases h : p x
    · simp only [Bool.false_eq_true,ite_false,Bool.false_or]; exact ih
    · rfl

def AxesD (s : Stmt) (p : Array Int) :=
  (List.range (s.axes.size-1)).map fun i => (i,s.axes[i+1]!.star p[i+1]!)
def BoxesD (s : Stmt) (j : Int) :=
  (List.range s.words.size).map fun w =>
    ((List.range (s.axes.size-1)).map fun i => cut s true (i+1) w j).toArray

theorem star_neD (a : Axis) (x : Int) : (a.star x).toList ≠ [] := by
  simp only [Axis.star,Id.run,pure]; split <;> split <;> simp

theorem adm_loopD (s : Stmt) (p : Array Int) :
    admissible s true p ↔
    (∀ i, i < s.axes.size → s.axes[i]!.lo < p[i]! ∧ p[i]! < s.axes[i]!.hi) ∧
    ∀ j ∈ s.axes[0]!.star p[0]!, Covers (AxesD s p) (BoxesD s j) := by
  let bad := fun i : Nat => p[i]! ≤ s.axes[i]!.lo || p[i]! ≥ s.axes[i]!.hi
  let chk := fun j => !covers_bitmask (AxesD s p) (BoxesD s j)
  let ys := s.axes[0]!.star p[0]!
  have ne : ∀ t ∈ AxesD s p, t.2.toList ≠ [] := by
    intro t h; obtain ⟨i,_,rfl⟩ := List.mem_map.mp h; exact star_neD _ _
  have E : admissible s true p =
      (match (LoopD bad (List.range s.axes.size)).1 with
       | some b => b
       | none => match (LoopD chk ys.toList).1 with | some b => b | none => true) := by
    unfold admissible
    rw [Std.Legacy.Range.forIn_eq_forIn_range']
    simp only [Std.Legacy.Range.size,Nat.sub_zero,Nat.add_sub_cancel,Nat.div_one,
      ← List.range_eq_range',LoopD,Array.forIn_toList]
    simp only [Id.run,Bind.bind,Pure.pure,ys,bad,chk,AxesD,BoxesD,Bool.not_true,Bool.false_eq_true,ite_false]
    split <;> split <;> grind
  rw [E,loopD_eq,loopD_eq]
  have a : (List.range s.axes.size).any bad = false ↔
      (∀ i, i < s.axes.size → s.axes[i]!.lo < p[i]! ∧ p[i]! < s.axes[i]!.hi) := by
    simp [bad,List.any_eq_false]
  have b : ys.toList.any chk = false ↔
      ∀ j ∈ s.axes[0]!.star p[0]!, Covers (AxesD s p) (BoxesD s j) := by
    simp [ys,chk,covers_bitmask_eq,star_correct _ _ ne,Array.mem_iff_getElem]; grind
  rw [← a,← b]
  cases (List.range s.axes.size).any bad <;> cases ys.toList.any chk <;> simp

theorem orthants_mapD (f : Nat → Array Int) (xs : List Nat) (nd : xs.Nodup) (q : Chamber) :
    q ∈ orthants (xs.map (fun i => (i,f i))) ↔
    ∃ g : Nat → Int, (∀ i ∈ xs, g i ∈ f i) ∧ q = xs.map (fun i => (i,g i)) := by
  induction xs generalizing q with
  | nil => simp [orthants]
  | cons x xs ih =>
    obtain ⟨a,b⟩ := List.nodup_cons.mp nd
    simp only [List.map_cons,orthants,List.mem_flatMap,List.mem_map,ih b]
    constructor
    · rintro ⟨z,h,u,⟨g,t,rfl⟩,rfl⟩
      let v := fun i => if i = x then z else g i
      refine ⟨v,?_,?_⟩
      · intro i m
        rcases List.mem_cons.mp m with rfl|m
        · simpa [v] using h
        · have ne : i ≠ x := by grind
          simpa [v,ne] using t i m
      · simp only [v,ite_true,List.cons.injEq,true_and]
        apply List.map_congr_left
        intro i m; have ne : i ≠ x := by grind
        simp [ne]
    · rintro ⟨g,h,rfl⟩
      exact ⟨g x,by simpa using h x (by simp),_,⟨g,fun i m => h i (by simp [m]),rfl⟩,rfl⟩

def ChoicesD (s : Stmt) (p : Array Int) (x : Point (Dim s)) :=
  ∀ d : Fin (Dim s), x d ∈ s.axes[d.val]!.star p[d.val]!
def AllCutsD (s : Stmt) (hd : 0 < s.axes.size) (x : Point (Dim s)) :=
  ∃ w, w < s.words.size ∧ ∀ d : Fin (Dim s), d.val ≠ 0 →
    (cut s true d.val w (x ⟨0,hd⟩)).has (x d)

theorem covers_cutsD (s : Stmt) (p : Array Int) (j : Int) :
    Covers (AxesD s p) (BoxesD s j) ↔
    ∀ g : Nat → Int, (∀ i, i < s.axes.size-1 → g i ∈ s.axes[i+1]!.star p[i+1]!) →
    ∃ w, w < s.words.size ∧ ∀ i, i < s.axes.size-1 → (cut s true (i+1) w j).has (g i) := by
  let n := s.axes.size-1
  let f := fun i : Nat => s.axes[i+1]!.star p[i+1]!
  have eq (w i : Nat) (h : i < n) :
      ((List.range n).map fun k => cut s true (k+1) w j).toArray[i]! = cut s true (i+1) w j := by
    rw [getElem!_pos _ i (by simpa using h)]
    simp
  constructor
  · intro t g hg
    have m := (orthants_mapD f (List.range n) List.nodup_range _).mpr
      ⟨g,fun i h => hg i (List.mem_range.mp h),rfl⟩
    obtain ⟨b,h,u⟩ := t _ m
    obtain ⟨w,a,rfl⟩ := List.mem_map.mp h
    refine ⟨w,List.mem_range.mp a,?_⟩
    intro i hi
    have v := u (i,g i) (List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩)
    simpa only [n,eq w i hi] using v
  · intro t q h
    obtain ⟨g,hg,rfl⟩ := (orthants_mapD f (List.range n) List.nodup_range q).mp h
    obtain ⟨w,a,u⟩ := t g (fun i m => hg i (List.mem_range.mpr m))
    refine ⟨_,List.mem_map.mpr ⟨w,List.mem_range.mpr a,rfl⟩,?_⟩
    intro z hz
    obtain ⟨i,m,rfl⟩ := List.mem_map.mp hz
    have hi := List.mem_range.mp m
    simpa only [n,eq w i hi] using u i hi

theorem admissible_starD (s : Stmt) (hd : 0 < s.axes.size) (p : Array Int) :
    admissible s true p ↔
      (∀ i, i < s.axes.size → s.axes[i]!.lo < p[i]! ∧ p[i]! < s.axes[i]!.hi) ∧
      ∀ x, ChoicesD s p x → AllCutsD s hd x := by
  rw [adm_loopD]
  apply and_congr_right; intro _
  simp only [covers_cutsD]
  constructor
  · intro h x g
    let z : Fin (Dim s) := ⟨0,hd⟩
    let f := fun i : Nat => if a : i+1 < s.axes.size then x ⟨i+1,a⟩ else 0
    obtain ⟨w,m,v⟩ := h (x z) (g z) f (by
      intro i hi; have u : i+1 < s.axes.size := by omega
      simp only [f,dite_eq_left u]; exact g ⟨i+1,u⟩)
    refine ⟨w,m,?_⟩
    rintro ⟨i,hi⟩ u
    cases i
    · contradiction
    · rename_i i; simpa [f,hi,z] using v i (by unfold Dim at hi;omega)
  · intro h j m g hg
    let x := fun i : Fin (Dim s) => if i.val = 0 then j else g (i.val-1)
    obtain ⟨w,a,u⟩ := h x (by
      rintro ⟨i,hi⟩
      cases i
      · exact m
      · rename_i i; simpa [x] using hg i (by unfold Dim at hi;omega))
    exact ⟨w,a,fun i hi => by simpa [x] using u ⟨i+1,by unfold Dim;omega⟩ (by simp)⟩
end RN
