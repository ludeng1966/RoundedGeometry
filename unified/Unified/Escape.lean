import Unified.AnchorMetric

/-! A cube with radius above the anchor half-width reaches a non-live
neighbor at the same other two inputs, wherever the center lies in the
live cell. A safe cube must then be supported by a vertical station. -/
open Lean.Grind Std
namespace Unified
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
open RN Wiring Wiring.Frame Margin
namespace Rails
variable {f : Formula} {t : Nat} {e : K}
open Pillar
attribute [local instance] Semiring.natCast Ring.intCast
variable {p q : Site} {k l x z : Int} {j : Nat} {v : Port}

theorem off_live {a : K} (u : Anchor f k) (b : Live k) (large : step K f t < e)
    (s : RealAxis.Cell (delta K f t) (format f) (anchorRank f k) a) :
    ∃ m y, Next k m ∧ ¬ Live m ∧ (a-e ≤ y ∧ y ≤ a+e) ∧
      RealAxis.Slot (delta K f t) (format f) (first f 0) (last f 0) (anchorRank f m) y := by
  let D := delta K f t
  let F := format f
  let i := anchorRank f k
  let c := RealAxis.centre D F i
  let r := step K f t
  have d : 0 < D := delta_pos K f t
  have pos : 0 < r := step_pos K f t
  have lr : r < e := large
  obtain ⟨l,h⟩ := live_limits u b
  change first f 0 < i at l
  change i < last f 0 at h
  have walls : RealAxis.wall D F (i-1) = c-r ∧ RealAxis.wall D F i = c+r :=
    anchor_walls u b t
  change RealAxis.Cell D F i a at s
  unfold RealAxis.Cell at s
  have small : ∃ η, 0 < η ∧ η < D ∧ η < e-r := by
    by_cases q : D < e-r
    · exact ⟨D/2,by grind,by grind,by grind⟩
    exact ⟨(e-r)/2,by grind,by grind,by grind⟩
  obtain ⟨η,hη,hD,he⟩ := small
  by_cases v : c ≤ a
  · refine ⟨k+1,c+r+η,by unfold Next; omega,by unfold Live at *; omega,by grind,?_⟩
    rw [anchor_rank_step]
    have g := RealAxis.gap d F i
    have g' := RealAxis.gap d F (i+1)
    change RealAxis.Slot D F _ _ (i+1) _
    apply RealAxis.slot_inside d (by omega) (by omega)
    · unfold RealAxis.lower
      rw [ite_eq_right (by omega),show i+1-1=i by omega]; grind
    unfold RealAxis.upper
    split <;> grind
  refine ⟨k-1,c-r-η,by unfold Next; omega,by unfold Live at *; omega,by grind,?_⟩
  have g := RealAxis.around d F (i-1)
  rw [show anchorRank f (k-1) = i-1 by unfold i anchorRank; omega]
  change RealAxis.Slot D F _ _ (i-1) _
  apply RealAxis.slot_inside d (by omega) (by omega)
  · unfold RealAxis.lower
    split <;> grind
  unfold RealAxis.upper
  rw [ite_eq_right (by omega)]
  grind

def Posts (f : Formula) (p : Site) := ∃ j v, Station (geom f) j v p
def original (f : Formula) (K : Type) [LE K] [LT K] [Field K] (t : Nat) :=
  (cells f (delta K f t)).Region (Occupied (geom f))

theorem original_eq (f : Formula) (t : Nat) :
    ShiftedPhysical f K t (words f false 0) = original f K t := by
  rw [shift_physical,physical_grid (delta_pos K f t) (old_good f),old_exact]; rfl

theorem projects {y : VecD K 3} (large : step K f t < e)
    (safe : SafeMargin (original f K t) e y) :
    (cells f (delta K f t)).Region (Posts f) y := by
  have epos := step_pos K f t
  obtain ⟨p,occ,m⟩ := safe y (fun _ => by grind)
  refine ⟨p,?_,m⟩
  rcases occ with post|floor
  · exact post
  obtain ⟨l,b,n,nl,a,w⟩ := off_live floor.1 floor.2.1 large (m 0).2
  let z : VecD K 3 := fun i => if i=0 then b else y i
  have close : ClosedBallD y e z := by
    intro i
    unfold z
    split
    · rename_i g; exact g.symm ▸ a
    grind
  obtain ⟨q,o,u⟩ := safe z close
  have rank : coords f q = coords f ⟨l,p.x,p.z⟩ := by
    funext i
    apply RealAxis.unique (delta_pos K f t) (u i).2
    refine each (P:=fun i => RealAxis.Cell (delta K f t) (format f)
      (coords f ⟨l,p.x,p.z⟩ i) (z i)) w.2 ?_ ?_ i
    · change RealAxis.Cell _ _ (coords f p 1) (y 1)
      exact (m 1).2
    change RealAxis.Cell _ _ (coords f p 2) (y 2)
    exact (m 2).2
  have eq : q = ⟨l,p.x,p.z⟩ := by
    have x := congrArg (fromCoords f) rank
    rwa [from_to,from_to] at x
  subst q
  rcases o with ⟨j,v,jv⟩|g
  · exact ⟨j,v,(jv.lift n floor.1 floor.2.1).1⟩
  exact False.elim (nl g.2.1)

end Rails
end Unified
