import Unified.PromiseTransfer

/-! The entire union is eroded just once. For a centre below the old
clip, its closed unit cube contains the upper tie of the odd slice.
The tie has the same rounded anchor as the old lower clip. -/
open Lean.Grind Std
namespace Unified
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
open RN Wiring Wiring.Frame Margin
namespace Rails
variable {f : Formula} {t : Nat} {e : K}

open Pillar
namespace Endpoint
attribute [local instance] Semiring.natCast Ring.intCast
variable {p q : Site} {k l x z : Int} {j : Nat} {v : Port} {b c : Bool}

variable {a : VecD K 3}

def Outer (f : Formula) (a : VecD K 3) :=
  (cells f (D K f)).Region (Deck f) a

theorem raw_outer (h : Raw f a) (l : edgeY K f ≤ a 0) : Outer f a := by
  obtain ⟨⟨cy,cx,cz⟩,p,r,m⟩ := h
  have member : (cells f (D K f)).Member p a := by
    intro i
    have clip : RealAxis.InClip (D K f) (format f) (first f i) (last f i) (a i) := by
      refine each (P:=fun j => RealAxis.InClip (D K f) (format f) (first f j) (last f j) (a j))
        ⟨l,cy.2⟩ ⟨le_trans (left_old f) cx.1,cx.2⟩ cz i
    exact ⟨clip,(r i).2⟩
  have box : Box f p := range_iff.mp (fun i => RealAxis.slot_idx (pos K f) (member i))
  exact ⟨p,only_deck ⟨box,m⟩ (restrict_left (member 1) cx.1),member⟩

theorem edge_top (f : Formula) : edgeY K f ≤ C K f (last f 0) := by
  have := old_above (K:=K) f
  have top : oldY K f+1 ≤ C K f (last f 0) := (old_top f).1.2
  grind

theorem tie_rewrite (h : Raw f (triple (pinY K f+1) (a 1) (a 2))) :
    Raw f (triple (edgeY K f) (a 1) (a 2)) := by
  have g := gap_edge (K:=K) f
  obtain ⟨clip,p,r,ok⟩ := h
  have tie := edge_cells (K:=K) f (y:=pinY K f+1) (by grind) (by grind)
  have cen := edge_cells (K:=K) f (y:=edgeY K f) (by grind) (by grind)
  have same := RealAxis.unique (pos K f) (r 0).2 tie
  refine ⟨⟨⟨?_,edge_top f⟩,clip.2⟩,p,?_,ok⟩
  · change pinY K f-1 ≤ edgeY K f
    grind
  refine each (P:=fun i => Rounds (D K f) (format f)
      (triple (edgeY K f) (a 1) (a 2) i) (coords f p i)) ?_ (r 1) (r 2)
  exact ⟨(r 0).1,by rw [same]; exact cen⟩

omit [LE K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] in
theorem push_edge (l : a 0 < edgeY K f) :
    push 0 (edgeY K f) a = triple (edgeY K f) (a 1) (a 2) := by
  funext i
  rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl <;> simp [push,l,triple]

theorem project_safe (s : SafeMargin (Raw f) 1 a) :
    Outer f (push 0 (edgeY K f) a) := by
  by_cases l : edgeY K f ≤ a 0
  · rw [push_fix l]
    exact raw_outer (s a (fun _ => by grind)) l
  have g := gap_edge (K:=K) f
  have y := margin_lower s (by grind)
  have ball : ClosedBallD a 1 (triple (pinY K f+1) (a 1) (a 2)) := by
    refine each (P:=fun i => a i-1 ≤ triple (pinY K f+1) (a 1) (a 2) i ∧
      triple (pinY K f+1) (a 1) (a 2) i ≤ a i+1) ?_ ?_ ?_ <;> simp [triple] <;> grind
  rw [push_edge (by grind)]
  exact raw_outer (tie_rewrite (a:=a) (s _ ball)) (le_refl _)


theorem deck_chains (K : Type) [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K]
    [Field K] [OrderedRing K] (f : Formula) : (cells f (D K f)).Chains (Deck f) Touch := by
  have d := pos K f
  have g : (cells f (D K f)).Regular (Deck f) := by
    refine ⟨fun _ _ _ h => RealAxis.slot_hull h,?_,?_⟩
    · intro p a i x l u
      have v := range_iff.mpr a.box i
      exact RealAxis.slot_inside d v.1 v.2 l u
    intro p q _ _ i x xp xq y h
    have eq : coords f p i = coords f q i := RealAxis.unique d xp.2 xq.2
    simp only [cells,eq] at h ⊢; exact h
  exact Products.chains_of_contacts g ((finite_box f).sub (fun _ h => h.box))
    fun _ _ a b _ u w => .step a b (raw_meeting d a.box b.box u w)

def foot (f : Formula) (b : Bool) : Site := ⟨edgeK f,rootX f,rowZ f b⟩

theorem foot_cap (f : Formula) (b : Bool) : Cap f b (foot f b) := by
  have x := root_space f
  have z := (occupied_box (tip_station f b).inSet).2.2.2
  refine ⟨⟨edge_anchor f,?_,?_,z⟩,Int.le_refl _,row_band b ?_ ?_⟩ <;>
    simp only [foot,edgeK,probeK] <;> omega

theorem foot_member (f : Formula) (b : Bool) :
    (cells f (D K f)).Member (foot f b) (push 0 (edgeY K f) (pin K f b)) := by
  have h := gap_edge (K:=K) f
  rw [push_edge (by change pinY K f < edgeY K f; grind)]
  refine each (P:=fun i => (cells f (D K f)).slot (foot f b) i
    (triple (edgeY K f) (X K f) (Z K f b) i)) ?_ ?_ ?_
  · exact ⟨⟨le_refl _,edge_top f⟩,edge_cells f (by change pinY K f+1 ≤ edgeY K f; grind) (le_refl _)⟩
  · exact x_slot (y:=X K f) (f:=f) (by grind) (by grind)
  exact z_slot (y:=Z K f b) (f:=f) (b:=b) (by grind) (by grind)

theorem closed_only (complete : CompleteD K)
    (h : ArcD (SafeMargin (Raw f) 1) (pin K f false) (pin K f true)) : Truth f := by
  have w := h.image (push_cont 0 (edgeY K f)) (fun _ s => project_safe s)
  have one := foot_cap f false
  have two := foot_cap f true
  have path := deck_chains K f _ _ (.inr ⟨false,one⟩) (.inr ⟨true,two⟩) _ _
    (foot_member f false) (foot_member f true) (w.same complete)
  exact deck_truth path one two

theorem endpoint_iff (complete : CompleteD K) (f : Formula) :
    ArcD (SafeMargin (Raw f) 1) (pin K f false) (pin K f true) ↔ Truth f :=
  ⟨closed_only complete,closed_true⟩

end Endpoint
end Rails
end Unified
