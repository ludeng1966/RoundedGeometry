import RN32Proof.Stream
open Lean.Grind Std
namespace RN
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
variable [DecidableLE K] [DecidableEq K] [DecidableLT K]
variable {s : Stmt} {f : Int → K}

def advanceD (s : Stmt) (f : Int → K) (r : K) (x : VecD K (Dim s)) :
    List (TransitD K (Dim s)) → Option (VecD K (Dim s))
  | [] => some x
  | v::vs => if checkLegD s f r x v then advanceD s f r v.dest vs else none

theorem shrinkLegD {r a : K} {x : VecD K (Dim s)} {v : TransitD K (Dim s)}
    (le : a ≤ r) (h : checkLegD s f r x v) : checkLegD s f a x v := by
  simp only [checkLegD,checkWithD,Bool.and_eq_true,decide_eq_true_eq] at h ⊢
  refine ⟨h.1,fun i => ?_⟩
  have t := h.2 i
  grind

theorem chunk_feedD {r a : K} {x y : VecD K (Dim s)} {xs ys : List (TransitD K (Dim s))}
    (le : a ≤ r) (h : advanceD s f r x xs = some y) (tail : feedD s f a y ys) :
    feedD s f a x (xs ++ ys) := by
  induction xs generalizing x with
  | nil => simp [advanceD] at h;subst x;exact tail
  | cons v vs ih =>
    rw [advanceD] at h
    split at h
    · rename_i c
      exact Bool.and_eq_true_iff.mpr ⟨shrinkLegD le c,ih h⟩
    · contradiction

theorem chunk_verifyD {r a : K} {y : VecD K (Dim s)} {xs ys : List (TransitD K (Dim s))}
    (le : a ≤ r) (h : advanceD s f r (PinD s f 0) xs = some y)
    (tail : feedD s f a y ys) (ends : starEndsD (xs ++ ys)) (pos : 0 < a) :
    verifyTubeD s f a (xs ++ ys) = some a := by
  have z := chunk_feedD le h tail
  simp [verifyTubeD,pos,ends,z]

omit [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] in
theorem advance_appendD {r : K} {x y : VecD K (Dim s)} {xs : List (TransitD K (Dim s))}
    (ok : advanceD s f r x xs = some y) (ys : List (TransitD K (Dim s))) :
    advanceD s f r x (xs ++ ys) = advanceD s f r y ys := by
  induction xs generalizing x with
  | nil => simp [advanceD] at ok; subst x; rfl
  | cons leg rest ih =>
    rw [advanceD] at ok
    split at ok
    · rename_i test; rw [List.cons_append,advanceD,ite_eq_left test]; exact ih ok
    · contradiction

theorem advance_shrinkD {r a : K} {x y : VecD K (Dim s)} {xs : List (TransitD K (Dim s))}
    (le : a ≤ r) (ok : advanceD s f r x xs = some y) : advanceD s f a x xs = some y := by
  induction xs generalizing x with
  | nil => exact ok
  | cons leg rest ih =>
    rw [advanceD] at ok
    split at ok
    · rename_i test; rw [advanceD,ite_eq_left (shrinkLegD le test)]; exact ih ok
    · contradiction

omit [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K]
theorem advance_feed_iffD (s : Stmt) (f : Int → K) (r : K) (x : VecD K (Dim s))
    (xs ys : List (TransitD K (Dim s))) :
    feedD s f r x (xs ++ ys) = true ↔ ∃ y, advanceD s f r x xs = some y ∧ feedD s f r y ys := by
  induction xs generalizing x with
  | nil => simp [advanceD]
  | cons leg rest ih =>
    rw [List.cons_append,feedD,advanceD]; split <;> simp_all

theorem chunk_verify_iffD (s : Stmt) (f : Int → K) (radius : K)
    (xs ys : List (TransitD K (Dim s))) : verifyTubeD s f radius (xs ++ ys) = some radius ↔
    0 < radius ∧ starEndsD (xs ++ ys) ∧ ∃ y, advanceD s f radius (PinD s f 0) xs = some y ∧
      feedD s f radius y ys := by
  simp [verifyTubeD,advance_feed_iffD,and_assoc]

abbrev MemoD (s : Stmt) (f : Int → K) := Option {leg : TransitD K (Dim s) // EvidenceD s f leg}

def memoEvidenceD (s : Stmt) (f : Int → K) (prev : MemoD s f) (leg : TransitD K (Dim s)) : Bool :=
  match prev with
  | none => decide (EvidenceD s f leg)
  | some old => decide (leg.source = old.val.source ∧ ∀ axis,
      leg.tile.lo axis = old.val.tile.lo axis ∧ leg.tile.hi axis = old.val.tile.hi axis) ||
      decide (EvidenceD s f leg)

omit [LT K] [Field K] [DecidableLT K] in
theorem memoEvidence_eqD (prev : MemoD s f) (leg : TransitD K (Dim s)) :
    memoEvidenceD s f prev leg = decide (EvidenceD s f leg) := by
  cases prev with
  | none => rfl
  | some old =>
    rw [memoEvidenceD,Bool.eq_iff_iff,Bool.or_eq_true,decide_eq_true_eq,decide_eq_true_eq]
    refine ⟨fun h => h.elim ?_ id,Or.inr⟩
    rintro ⟨src,coords⟩
    have same : leg.tile = old.val.tile := by
      have lo := funext fun axis => (coords axis).1
      have hi := funext fun axis => (coords axis).2
      change TileD.mk leg.tile.lo leg.tile.hi = TileD.mk old.val.tile.lo old.val.tile.hi
      rw [lo,hi]
    unfold EvidenceD; rw [same,src]; exact old.property

def memoCheckD (s : Stmt) (f : Int → K) (r : K) (x : VecD K (Dim s)) (prev : MemoD s f)
    (leg : TransitD K (Dim s)) := checkWithD s f r x leg (memoEvidenceD s f prev leg)

theorem memoCheck_eqD (s : Stmt) (f : Int → K) (r : K) (x : VecD K (Dim s)) (prev : MemoD s f)
    (leg : TransitD K (Dim s)) : memoCheckD s f r x prev leg = checkLegD s f r x leg := by
  rw [memoCheckD,memoEvidence_eqD]; rfl

theorem memo_validD {prev : MemoD s f} {leg : TransitD K (Dim s)} {r : K} {x : VecD K (Dim s)}
    (h : memoCheckD s f r x prev leg) : EvidenceD s f leg := by
  simp only [memoCheck_eqD,checkLegD,checkWithD,Bool.and_eq_true,decide_eq_true_eq] at h
  exact h.1.1.1

def cachedAdvanceD (s : Stmt) (f : Int → K) (r : K) (x : VecD K (Dim s)) (prev : MemoD s f) :
    List (TransitD K (Dim s)) → Option (VecD K (Dim s))
  | [] => some x
  | leg::tail => if ok : memoCheckD s f r x prev leg then
      cachedAdvanceD s f r leg.dest (some ⟨leg,memo_validD ok⟩) tail else none

theorem cachedAdvance_eqD (s : Stmt) (f : Int → K) (r : K) (x : VecD K (Dim s))
    (prev : MemoD s f) (xs : List (TransitD K (Dim s))) :
    cachedAdvanceD s f r x prev xs = advanceD s f r x xs := by
  induction xs generalizing x prev with
  | nil => rfl
  | cons leg tail ih =>
    rw [cachedAdvanceD,advanceD]; split <;> rename_i h <;> rw [memoCheck_eqD] at h
    · rw [ite_eq_left h]; apply ih
    · rw [ite_eq_right h]

def cachedFeedD (s : Stmt) (f : Int → K) (r : K) (x : VecD K (Dim s))
    (xs : List (TransitD K (Dim s))) :=
  match cachedAdvanceD s f r x none xs with
  | some dest => feedD s f r dest []
  | none => false

theorem cachedFeed_eqD (s : Stmt) (f : Int → K) (r : K) (x : VecD K (Dim s))
    (xs : List (TransitD K (Dim s))) : cachedFeedD s f r x xs = feedD s f r x xs := by
  have h := advance_feed_iffD s f r x xs []
  rw [List.append_nil] at h
  rw [cachedFeedD,cachedAdvance_eqD,Bool.eq_iff_iff,h]
  cases advanceD s f r x xs <;> simp

def firstStarD {dim : Nat} (steps : List (TransitD Rat dim)) : Bool :=
  decide (steps.head?.map TransitD.source = some (.star 0))

def finalStarD {dim : Nat} (steps : List (TransitD Rat dim)) : Bool :=
  decide (steps.getLast?.map TransitD.source = some (.star 1))

theorem starEnds_iffD {dim : Nat} (steps : List (TransitD Rat dim)) :
    starEndsD steps = true ↔ firstStarD steps ∧ finalStarD steps := by
  simp only [starEndsD,firstStarD,finalStarD,decide_eq_true_eq]
  generalize steps.head? = first
  generalize steps.getLast? = last
  split <;> simp_all <;> grind [Option.map,TransitD]

theorem first_appendD {dim : Nat} {past : List (TransitD Rat dim)} (ok : firstStarD past)
    (more : List (TransitD Rat dim)) : firstStarD (past ++ more) := by
  cases past with
  | nil => contradiction
  | cons => exact ok

theorem final_appendD {dim : Nat} (past : List (TransitD Rat dim)) {more : List (TransitD Rat dim)}
    (ok : finalStarD more) : finalStarD (past ++ more) := by
  unfold finalStarD at *
  rw [List.getLast?_append]
  cases h : more.getLast? <;> rw [h] at ok
  · contradiction
  · exact ok

abbrev RationalLegD (s : Stmt) := TransitD Rat (Dim s)
def AcceptedTubeD (s : Stmt) (radius : Rat) :=
  ∃ steps : List (RationalLegD s), verifyTubeD s dyadicD radius steps = some radius

structure CursorD (s : Stmt) where
  point : VecD Rat (Dim s)
  cap : Rat
  seen : Bool
  valid : ∃ past : List (RationalLegD s),
    advanceD s dyadicD cap (PinD s dyadicD 0) past = some point ∧
    (if seen then firstStarD past = true else past = [])

def initialCursorD (s : Stmt) : CursorD s :=
  ⟨PinD s dyadicD 0,2^256,false,[],rfl,rfl⟩

theorem cursor_firstD (cursor : CursorD s) (more : List (RationalLegD s))
    (start : cursor.seen || firstStarD more) {radius : Rat} (le : radius ≤ cursor.cap) :
    ∃ past, advanceD s dyadicD radius (PinD s dyadicD 0) past = some cursor.point ∧
      firstStarD (past ++ more) := by
  obtain ⟨past,h,prev⟩ := cursor.valid
  refine ⟨past,advance_shrinkD le h,?_⟩
  split at prev
  · exact first_appendD prev more
  · rename_i fresh; subst past; simpa [fresh] using start

def flushD (cursor : CursorD s) (candidate : Rat) (more : List (RationalLegD s)) :
    Except String {next : CursorD s // next.cap ≤ cursor.cap ∧ next.cap ≤ candidate} := do
  let radius := min cursor.cap candidate
  if start : cursor.seen || firstStarD more then
    match checked : cachedAdvanceD s dyadicD radius cursor.point none more with
    | none => throw "prefix"
    | some dest =>
      have le : radius ≤ cursor.cap := by unfold radius; grind
      have valid : ∃ past, advanceD s dyadicD radius (PinD s dyadicD 0) past = some dest ∧
          firstStarD past := by
        obtain ⟨past,h,star⟩ := cursor_firstD cursor more start le
        rw [cachedAdvance_eqD] at checked
        exact ⟨past ++ more,by rw [advance_appendD h]; exact checked,star⟩
      return ⟨⟨dest,radius,true,valid⟩,le,by change radius ≤ candidate; unfold radius; grind⟩
  else throw "first star"

def finishD (cursor : CursorD s) (candidate : Rat) (more : List (RationalLegD s)) :
    Except String {radius : Rat // AcceptedTubeD s radius ∧ radius ≤ cursor.cap ∧ radius ≤ candidate} := do
  let radius := min cursor.cap candidate
  if ok : 0 < radius ∧ (cursor.seen || firstStarD more) ∧ finalStarD more ∧
      cachedFeedD s dyadicD radius cursor.point more then
    have le : radius ≤ cursor.cap := by unfold radius; grind
    have valid : AcceptedTubeD s radius := by
      obtain ⟨pos,start,stop,feed⟩ := ok
      obtain ⟨past,h,star⟩ := cursor_firstD cursor more start le
      rw [cachedFeed_eqD] at feed
      exact ⟨past ++ more,(chunk_verify_iffD _ _ _ _ _).mpr
        ⟨pos,(starEnds_iffD _).mpr ⟨star,final_appendD past stop⟩,_,h,feed⟩⟩
    return ⟨radius,valid,le,by unfold radius; grind⟩
  else throw "suffix"
end RN
