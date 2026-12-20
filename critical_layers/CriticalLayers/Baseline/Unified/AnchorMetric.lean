import Unified.LocalScale

/-!
Exact anchor widths. A live slice is an even finite rank strictly inside
the clip. Both of its outer walls belong to that rank.
-/
open Lean.Grind Std
namespace Unified
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
open RN Wiring Wiring.Frame Margin
namespace Rails
variable {f : Formula} {t : Nat} {e : K}
open Pillar
attribute [local instance] Semiring.natCast Ring.intCast
variable {p q : Site} {k l x z : Int} {j : Nat} {v : Port}

theorem step_pos (K : Type) [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K]
    [Field K] [OrderedRing K] (f : Formula) (t : Nat) : 0 < step K f t :=
  OrderedRing.mul_pos (OrderedRing.pos_intCast_of_pos _ (Frame.unit_pos f)) (delta_pos K f t)

theorem live_inside (a : Anchor f k) (b : Live k) :
    scale f.n/2 < k ∧ k < 3*scale f.n/2-1 := by
  have := scale_mod f.n
  unfold Anchor Live at *
  omega

theorem live_even (b : Live k) (f : Formula) : Rank.even (format f) (anchorRank f k) := by
  have := block_even f (baseExp f)
  have := tick_mod f
  rw [Rank.parity]
  unfold Live at b
  unfold anchorRank
  omega

theorem live_limits (a : Anchor f k) (b : Live k) :
    first f 0 < anchorRank f k ∧ anchorRank f k < last f 0 := by
  have := live_inside a b
  simp [first,last,coords,triple,anchorRank]; omega

theorem anchor_walls (a : Anchor f k) (b : Live k) (t : Nat) :
    let D := delta K f t
    let F := format f
    let r := anchorRank f k
    RealAxis.wall D F (r-1) = RealAxis.centre D F r - step K f t ∧
    RealAxis.wall D F r = RealAxis.centre D F r + step K f t := by
  have m := live_inside a b
  have l := val_anchor (f:=f) (k:=k-1) (by unfold Anchor; omega)
  have h := val_anchor (f:=f) (k:=k+1) (by unfold Anchor; omega)
  have v := val_anchor a
  rw [show anchorRank f (k-1) = anchorRank f k-1 by unfold anchorRank; omega] at l
  rw [anchor_rank_step] at h
  let r := anchorRank f k
  have eq : Rank.wall (format f) 1 (r-1) + unit f = 2*Rank.val (format f) r ∧
      Rank.wall (format f) 1 r = 2*Rank.val (format f) r + unit f := by
    simp only [Rank.wall,r,Int.natCast_one,Int.mul_one,show anchorRank f k-1+1=anchorRank f k by omega,
      l,h,v]
    grind
  have ll := congrArg (RealAxis.embed (delta K f t)) eq.1
  rw [RealAxis.embed_add] at ll
  simp only [RealAxis.wall,RealAxis.centre,step,r,eq.2,RealAxis.embed_add] at ll ⊢
  grind

theorem center_slot {i l h : Int} {y δ : K} {F : Rank.Format} (d : 0 < δ)
    (s : l < i) (t : i < h) (even : Rank.even F i)
    (lo : RealAxis.wall δ F (i-1) ≤ y) (hi : y ≤ RealAxis.wall δ F i) :
    RealAxis.Slot δ F l h i y := by
  have a := (RealAxis.left_clip d F (i:=i) (l:=l) (by omega)).1
  have b := (RealAxis.right_clip d F (i:=i) (u:=h) (by omega)).1
  simp only [RealAxis.lower,RealAxis.upper,ite_eq_right (show i≠l by omega),
    ite_eq_right (show i≠h by omega)] at a b
  unfold RealAxis.Slot RealAxis.InClip RealAxis.Cell
  grind

theorem live_slot (a : Anchor f k) (b : Live k) {y : K}
    (lo : RealAxis.centre (delta K f t) (format f) (anchorRank f k)-step K f t ≤ y)
    (hi : y ≤ RealAxis.centre (delta K f t) (format f) (anchorRank f k)+step K f t) :
    RealAxis.Slot (delta K f t) (format f) (first f 0) (last f 0) (anchorRank f k) y := by
  obtain ⟨l,h⟩ := live_limits a b
  obtain ⟨m,n⟩ := anchor_walls (K:=K) a b t
  exact center_slot (delta_pos K f t) l h (live_even b f) (by rwa [m]) (by rwa [n])

end Rails
end Unified
