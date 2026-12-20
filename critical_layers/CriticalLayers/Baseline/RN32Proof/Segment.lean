import RN32Proof.DAGCore
open Lean.Grind Std
namespace RN
def CancelsD (s : Stmt) (idx : Nat) :=
  s.pts[0]![idx]! = -s.pts[0]![0]! ∧ s.pts[1]![idx]! = -s.pts[1]![0]!

def SegmentOKD (s : Stmt) (word : Nat) :=
  s.pts.size = 2 ∧ word < s.words.size ∧ ∀ axis : Fin (Dim s), axis.val ≠ 0 →
    let band := s.words[word]![axis.val-1]!
    (CancelsD s axis.val ∧ band.has 0) ∨
    ∀ outer center : Fin 2, band.has (plus (q s.pins[outer.val]![axis.val]! + q s.pins[center.val]![0]!))

instance segmentDecD (s : Stmt) (word : Nat) : Decidable (SegmentOKD s word) := by
  unfold SegmentOKD CancelsD; infer_instance

theorem plus_zeroD : plus 0 = 0 := by
  have low := (plus_spec 0).2.2 (-1) (by decide) (by decide)
  have high := (plus_spec 0).2.2 0 (by decide) (by decide)
  rw [show wall2 (-1) = -2 by rfl] at low
  rw [show wall2 0 = 2 by rfl] at high
  omega

theorem q_negD (idx : Int) : q (-idx) = -q idx := by
  by_cases zero : idx = 0
  · subst idx; rfl
  unfold q; rw [Int.natAbs_neg]; split <;> split <;> omega

theorem neg_wallD (idx : Int) : wall (-idx-1) = -wall idx := by
  unfold wall wall2
  rw [show -idx-1+1 = -idx by omega,show -idx-1 = -(idx+1) by omega,q_negD,q_negD,
    show -q (idx+1) + -q idx = -(q idx + q (idx+1)) by omega,Int.neg_mul]

theorem q_monoD {left right : Int} (le : left ≤ right) : q left ≤ q right := by
  by_cases eq : left = right
  · rw [eq]; omega
  exact Int.le_of_lt (strict (by omega))

theorem corner_bandD (band : Seg) (outer center : Fin 2 → Int) (out mid : Int)
    (ho : BetweenD (outer 0) (outer 1) out) (hc : BetweenD (center 0) (center 1) mid)
    (corners : ∀ a b, band.has (plus (q (outer a) + q (center b)))) :
    band.has (plus (q out + q mid)) := by
  have limits (coords : Fin 2 → Int) (idx : Int) (h : BetweenD (coords 0) (coords 1) idx) :
      ∃ low high, q (coords low) ≤ q idx ∧ q idx ≤ q (coords high) := by
    rcases h with h|h
    · exact ⟨0,1,q_monoD h.1,q_monoD h.2⟩
    · exact ⟨1,0,q_monoD h.1,q_monoD h.2⟩
  obtain ⟨lo,hi,lower,upper⟩ := limits outer out ho
  obtain ⟨minC,maxC,left,right⟩ := limits center mid hc
  have low := corners lo minC
  have high := corners hi maxC
  have := plus_mono (Int.add_le_add lower left)
  have := plus_mono (Int.add_le_add upper right)
  simp only [Seg.has,Bool.and_eq_true,decide_eq_true_eq] at low high ⊢; omega

variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
variable {s : Stmt}
attribute [local instance] Semiring.natCast Ring.intCast

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] in
theorem dyadic_negD (idx : Int) : dyadicD (-idx) = -dyadicD (K:=K) idx := by
  unfold dyadicD; rw [Ring.intCast_neg,Ring.neg_mul]

theorem opposite_rankD {idx : Int} {value : K} (atIdx : AtRankD (wallAxisD dyadicD) idx value) :
    AtRankD (wallAxisD dyadicD) (-idx) (-value) := by
  simp only [AtRankD,InAxis,wallAxisD,mesh_predD,mesh_wallD] at atIdx ⊢
  rw [neg_wallD,show wall (-idx) = -wall (idx-1) by
    rw [← neg_wallD,show -(idx-1)-1 = -idx by omega],dyadic_negD,dyadic_negD]
  have even : idx % 2 = 0 → -idx % 2 = 0 := by omega
  grind

def ClosedSegmentD (s : Stmt) (f : Int → K) :=
  ∀ time : K, 0 ≤ time → time ≤ 1 →
    PhysicalD s f (affineD (PinD s f 0) (PinD s f 1) time)

theorem segment_in_physicalD (good : GoodD s) {word : Nat} (ok : SegmentOKD s word) :
    ClosedSegmentD s (dyadicD (K:=K)) := by
  obtain ⟨size,valid,test⟩ := ok
  let unit := dyadicD (K:=K)
  let first := PinD s unit 0
  let last := PinD s unit 1
  have clipped (idx : Nat) (bound : idx < s.pts.size) : ClipD s unit false (PinD s unit idx) :=
    fun axis => ⟨(emb_leD dyadic_orderD _ _).mpr ((good.points idx bound).2 _ axis.isLt).1,
      (emb_leD dyadic_orderD _ _).mpr ((good.points idx bound).2 _ axis.isLt).2⟩
  intro time low high
  let point := affineD first last time
  have seg : SegmentD first last point := fun axis => between_lineD _ _ _ low high
  have clip := clip_rectD s unit false first last (clipped 0 (by omega)) (clipped 1 (by omega)) point seg
  obtain ⟨rank,atRank⟩ := clip_rankD dyadic_orderD good clip
  have bound (axis : Fin (Dim s)) : BetweenD s.pins[0]![axis.val]! s.pins[1]![axis.val]! (rank axis) := by
    have left := pin_ranksD (K:=K) dyadic_orderD good (k:=0) (by omega) axis
    have right := pin_ranksD (K:=K) dyadic_orderD good (k:=1) (by omega) axis
    have ord := axis_orderD (dyadic_orderD (K:=K))
    rcases seg axis with h|h
    · exact .inl ⟨rank_orderD ord left (atRank axis) h.1,rank_orderD ord (atRank axis) right h.2⟩
    · exact .inr ⟨rank_orderD ord right (atRank axis) h.1,rank_orderD ord (atRank axis) left h.2⟩
  let center : Fin (Dim s) := ⟨0,good.dim⟩
  refine ⟨clip,good.dim,rank,atRank,word,valid,?_⟩
  intro axis nonzero
  rcases test axis nonzero with ⟨cancel,zero⟩|corners
  · have firstEq : first axis = -first center := by
      change dyadicD (K:=K) s.pts[0]![axis.val]! = -dyadicD s.pts[0]![0]!
      rw [cancel.1,dyadic_negD]
    have lastEq : last axis = -last center := by
      change dyadicD (K:=K) s.pts[1]![axis.val]! = -dyadicD s.pts[1]![0]!
      rw [cancel.2,dyadic_negD]
    have opposite : point axis = -point center := by unfold point affineD; rw [firstEq,lastEq]; grind
    have neg := opposite_rankD (atRank center)
    rw [← opposite] at neg
    have ord := axis_orderD (dyadic_orderD (K:=K))
    have eq := Int.le_antisymm (rank_orderD ord (atRank axis) neg (by grind))
      (rank_orderD ord neg (atRank axis) (by grind))
    rw [eq,q_negD,show -q (rank center) + q (rank center) = 0 by omega,plus_zeroD]
    exact zero
  · exact corner_bandD _ (fun idx => s.pins[idx.val]![axis.val]!)
      (fun idx => s.pins[idx.val]![0]!) _ _ (bound axis) (bound center) corners

theorem segment_reachableD (good : GoodD s) {word : Nat} (ok : SegmentOKD s word) :
    ReachableD s (dyadicD (K:=K)) false := by
  have whole := segment_in_physicalD (K:=K) good ok
  have start := whole 0 (by grind) (by grind)
  have stop := whole 1 (by grind) (by grind)
  have edge (a b : VecD K (Dim s)) : affineD a b 0 = a ∧ affineD a b 1 = b := by
    constructor <;> funext axis <;> unfold affineD <;> grind
  rw [(edge _ _).1] at start; rw [(edge _ _).2] at stop
  exact ⟨by rw [ok.1]; decide,by rw [ok.1]; decide,start,stop,.leg whole⟩
end RN
