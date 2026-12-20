import RN32Proof.ShiftIsomorphism
import RN32Proof.Gluing
namespace RN
variable {s : Stmt} {o : Bool} {l h j k : Int} {w v : Nat}
theorem copy_life (cp : CopyOK s o l h) (hw : w < s.words.size)
    (a : l ≤ j) (b : j ≤ l+(h-l)/2) :
    liveND (cell s o (j+(h-l)/2) w) ↔ liveND (cell s o j w) := by
  apply forall_congr'
  intro i
  by_cases e : i.val = 0
  · simp [cell,e,Seg.live]
  simp only [cell,ite_eq_right e]
  exact (cut_translation (cp.2.2.2.2 _ i.isLt e) cp hw a b).life

theorem copy_directed (cp : CopyOK s o l h) (hw : w < s.words.size) (hv : v < s.words.size)
    (a : l ≤ j) (b : j ≤ l+(h-l)/2) (c : l ≤ k) (d : k ≤ l+(h-l)/2)
    (hx : liveND (cell s o j w)) (hy : liveND (cell s o k v)) (i : Fin (Dim s)) :
    Directed (cell s o j w i) (cell s o k v i)
      (cell s o (j+(h-l)/2) w i) (cell s o (k+(h-l)/2) v i) := by
  by_cases e : i.val = 0
  · have := cp.2.1
    simp only [cell,e,ite_true,Directed]; omega
  have ax := cp.2.2.2.2 _ i.isLt e
  have x := hx i
  have y := hy i
  simp only [cell,ite_eq_right e] at x y ⊢
  exact directed_motion (cut_translation ax cp hw a b) (cut_translation ax cp hv c d)
    ((ax.2 w hw).2.2.2 v hv) x y

theorem local_votes {x y X Y : Seg} (f : Directed x y X Y) (g : Directed y x Y X) :
    owns X Y = owns x y ∧ near X Y = near x y ∧ overlap X Y = overlap x y := by
  unfold Directed at f g
  refine ⟨Bool.eq_iff_iff.mpr ?_,Bool.eq_iff_iff.mpr ?_,Bool.eq_iff_iff.mpr ?_⟩
  all_goals simp only [owns,overlap,near,Bool.or_eq_true,Bool.and_eq_true,
    decide_eq_true_eq,beq_iff_eq]
  all_goals omega

theorem copy_edges (cp : CopyOK s o l h) (hw : w < s.words.size) (hv : v < s.words.size)
    (a : l ≤ j) (b : j ≤ l+(h-l)/2) (c : l ≤ k) (d : k ≤ l+(h-l)/2) :
    (liveND (cell s o (j+(h-l)/2) w) ↔ liveND (cell s o j w)) ∧
    (liveND (cell s o j w) → liveND (cell s o k v) →
    touch o (cell s o (j+(h-l)/2) w) (cell s o (k+(h-l)/2) v) =
      touch o (cell s o j w) (cell s o k v)) := by
  refine ⟨copy_life cp hw a b,?_⟩
  intro x y
  have f := copy_directed cp hw hv a b c d x y
  have g := copy_directed cp hv hw c d a b y x
  have t := fun i => local_votes (f i) (g i)
  apply Bool.eq_iff_iff.mpr
  simp only [touch_spec,contactP,fun i => (t i).1,fun i => (t i).2.1,
    fun i => (t i).2.2,fun i => (local_votes (g i) (f i)).1]
end RN
