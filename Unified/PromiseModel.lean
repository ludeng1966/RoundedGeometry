import Unified.PromiseSlots

/-!
Executable output in the same Program 3 language. Both tests in every
word use input 0, every format is the same, and only the lower clip has
changed. Probes and all box data are rational and independent of radius.
-/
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

def amount (f : Formula) (i : Int) := value (shifted f (shiftBy f)) i
def lowClip (f : Formula) : VecD Rat 3 :=
  triple (amount f (anchorRank f (pinK f))-1) (amount f (rank f (farL f+1)))
    (amount f (first f 2))
def instance3 (f : Formula) : Program 3 :=
  { program f (shiftBy f) (table f) with lo := lowClip f }
def fixed (f : Formula) (b : Bool) : VecD Rat 3 :=
  triple (amount f (anchorRank f (pinK f))) (amount f (rank f (rootX f)))
    (amount f (rank f (zInput f (rowZ f b))))

theorem amount_eq (f : Formula) (j : Int) : ratLineD (K:=K) (amount f j) = C K f j := by
  rw [amount,lift_value,unit_shift,shifted_center]

theorem embed_sub (r : Rat) : ratLineD (K:=K) (r-1) = ratLineD r - 1 := by
  have h := rationalLineD.add (K:=K) (r-1) 1
  rw [rat_oneD,show r-1+1=r by grind] at h
  grind

theorem fixed_eq (f : Formula) (b : Bool) : embedPointD (fixed f b) = pin K f b := by
  funext i
  refine each (P:=fun j => embedPointD (fixed f b) j = pin K f b j) ?_ ?_ ?_ i
  · exact amount_eq _ _
  · exact amount_eq _ _
  exact amount_eq _ _

def Inside (f : Formula) (a : VecD K 3) :=
  (pinY K f - 1 ≤ a 0 ∧ a 0 ≤ C K f (last f 0)) ∧
  (L K f ≤ a 1 ∧ a 1 ≤ C K f (last f 1)) ∧
  RealAxis.InClip (D K f) (format f) (first f 2) (last f 2) (a 2)

def Raw (f : Formula) (a : VecD K 3) :=
  Inside f a ∧ ∃ p : Site, (∀ i, Rounds (D K f) (format f) (a i) (coords f p i)) ∧
    ∃ w ∈ table f, Word.Accepts f p w

theorem clip_iff (f : Formula) (a : VecD K 3) :
    (∀ i, ratLineD ((instance3 f).lo i) ≤ a i ∧ a i ≤ ratLineD ((instance3 f).hi i)) ↔
    Inside f a := by
  let P := fun i => ratLineD ((instance3 f).lo i) ≤ a i ∧ a i ≤ ratLineD ((instance3 f).hi i)
  have all3 : (∀ i, P i) ↔ P 0 ∧ P 1 ∧ P 2 := ⟨fun h => ⟨h 0,h 1,h 2⟩,fun h => each h.1 h.2.1 h.2.2⟩
  rw [all3]
  change ((ratLineD (amount f (anchorRank f (pinK f))-1) ≤ a 0 ∧ a 0 ≤ ratLineD (amount f (last f 0))) ∧
    (ratLineD (amount f (rank f (farL f+1))) ≤ a 1 ∧ a 1 ≤ ratLineD (amount f (last f 1))) ∧
    (ratLineD (amount f (first f 2)) ≤ a 2 ∧ a 2 ≤ ratLineD (amount f (last f 2)))) ↔ _
  simp only [embed_sub,amount_eq]
  rfl

theorem semantics_eq (f : Formula) : (instance3 f).Region (K:=K) = Raw f := by
  funext a
  apply propext
  rw [Program.Region,clip_iff,Raw]
  apply and_congr_right
  intro _
  simp only [instance3,program,rows,unit_shift,shifted_rounds,shifted_center]
  constructor
  · rintro ⟨v,m,w,l,h⟩
    have e := to_from f v
    refine ⟨fromCoords f v,by rwa [e],w,l,(takes_iff (pos K f) (table_good f _ l) _).mp ?_⟩
    rw [e]; exact h
  rintro ⟨p,m,w,l,h⟩
  exact ⟨coords f p,m,w,l,(takes_iff (pos K f) (table_good f _ l) _).mpr h⟩


theorem sides_box (sx : Cut f 1 (rank f x) (a 1))
    (sz : Cut f 2 (rank f (zInput f z)) (a 2)) : Box f ⟨edgeK f,x,z⟩ := by
  have m := RealAxis.slot_idx (pos K f) sx
  change rank f (farL f) ≤ rank f x ∧ rank f x ≤ rank f (xHi f) at m
  unfold rank at m
  exact ⟨edge_anchor f,by change farL f ≤ x; omega,by change x ≤ xHi f; omega,vertical_slot sz⟩

theorem accept_of (y0 : pinY K f-1 ≤ a 0) (y1 : a 0 ≤ oldY K f+1)
    (x0 : L K f ≤ a 1) (g : Halo f k)
    (sy : RealAxis.Cell (D K f) (format f) (anchorRank f k) (a 0))
    (sx : Cut f 1 (rank f x) (a 1)) (sz : Cut f 2 (rank f (zInput f z)) (a 2))
    {w : Word} (issued : w ∈ table f) (ok : Word.Accepts f ⟨k,x,z⟩ w) : Raw f a := by
  have top : oldY K f+1 ≤ C K f (last f 0) := (old_top f).1.2
  refine ⟨⟨⟨y0,by grind⟩,⟨x0,sx.1.2⟩,sz.1⟩,⟨k,x,z⟩,?_,w,issued,ok⟩
  have r := input_ranks (sides_box sx sz)
  refine each (P:=fun i => Rounds (D K f) (format f) (a i) (coords f ⟨k,x,z⟩ i))
    ⟨halo_finite g,sy⟩ ?_ ?_
  · refine ⟨?_,sx.2⟩
    change FiniteRank _ (rank f x)
    have e := r.2.1
    change -_ < rank f x ∧ rank f x < 0 at e
    unfold FiniteRank; omega
  refine ⟨?_,sz.2⟩
  change FiniteRank _ (rank f (zInput f z))
  have e := r.2.2
  change -_ < rank f (zInput f z) ∧ rank f (zInput f z) < 0 at e
  unfold FiniteRank; omega

theorem lead_raw (b : Bool) (ly : pinY K f-1 ≤ a 0) (uy : a 0 ≤ oldY K f+1)
    (lx : L K f ≤ a 1) (ux : a 1 ≤ X K f+1)
    (lz : Z K f b-1 ≤ a 2) (uz : a 2 ≤ Z K f b+1) : Raw f a := by
  obtain ⟨k,l,h,g,sy⟩ := halo_cells f ly uy
  obtain ⟨x,m,n,sx⟩ := x_slots lx ux
  have sz := z_slot (y:=a 2) (f:=f) (b:=b) (by grind) (by grind)
  refine accept_of ly uy lx g sy sx sz (w:=lead f b) ?_ ?_
  · cases b <;> simp [table]
  exact ⟨lead_range g m n,(lead_band g (vertical_slot sz) b).mpr (row_band b l h)⟩

theorem shaft_raw (ly : pinY K f-1 < a 0) (uy : a 0 < pinY K f+1)
    (lx : L K f ≤ a 1) (ux : a 1 ≤ L K f+2)
    (lz : Z K f false-1 ≤ a 2) (uz : a 2 ≤ Z K f true+1) : Raw f a := by
  obtain ⟨z,l,h,sz⟩ := z_slots lz uz
  have g := (halo_start f).2
  have gs := gate_pass g
  have hy : a 0 ≤ oldY K f+1 := by
    have := old_above (K:=K) f
    have := gap_edge (K:=K) f
    grind
  refine accept_of (by grind) hy lx g ((pin_cell f).mpr ⟨ly,uy⟩) (left_slot (by grind) ux) sz
    (w:=shaft f) (by simp [table]) ?_
  exact ⟨Frame.tests.mpr ⟨gs.1,gs.2.mpr (by unfold pinK; omega)⟩,
    (halo_band g (vertical_slot sz) (r:=0) (s:=H f) (by unfold bottom; omega)
      (by unfold H; omega) (Int.le_refl _)).mpr (cross_band l h)⟩

end Endpoint
end Rails
end Unified
