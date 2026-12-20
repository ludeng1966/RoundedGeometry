import Unified.PromiseWords

/-! All physical lengths below are in the final format. One unit is
exactly the half spacing at the anchor. -/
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

def shiftBy (f : Formula) := prec f+1
abbrev D (K : Type) [Field K] (f : Formula) := delta K f (shiftBy f)
abbrev C (K : Type) [Field K] (f : Formula) := RealAxis.centre (D K f) (format f)
def Y (K : Type) [Field K] (f : Formula) (k : Int) := C K f (anchorRank f k)
def L (K : Type) [Field K] (f : Formula) := C K f (rank f (farL f+1))
def X (K : Type) [Field K] (f : Formula) := C K f (rank f (rootX f))
def rowZ (f : Formula) (b : Bool) := (tip f b).z
def Z (K : Type) [Field K] (f : Formula) (b : Bool) :=
  C K f (rank f (zInput f (rowZ f b)))

def pinK (f : Formula) := edgeK f-1
def pinY (K : Type) [Field K] (f : Formula) := Y K f (pinK f)
def edgeY (K : Type) [Field K] (f : Formula) := Y K f (edgeK f)
def oldY (K : Type) [Field K] (f : Formula) := Y K f (probeK f)
def pin (K : Type) [Field K] (f : Formula) (b : Bool) : VecD K 3 :=
  triple (pinY K f) (X K f) (Z K f b)
def origin (K : Type) [Field K] (f : Formula) (b : Bool) : VecD K 3 :=
  triple (oldY K f) (X K f) (Z K f b)

abbrev Cut (f : Formula) (i : Fin 3) (r : Int) (a : K) :=
  RealAxis.Slot (D K f) (format f) (first f i) (last f i) r a

theorem pos (K : Type) [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K]
    [Field K] [OrderedRing K] (f : Formula) : 0 < D K f := delta_pos _ _ _

theorem unit_length (f : Formula) : step K f (shiftBy f) = 1 := by
  have z := scale_clear (K:=K) f 0
  simpa only [Nat.add_zero,Semiring.pow_zero,shiftBy] using z

theorem side_length (f : Formula) : RealAxis.embed (D K f) (4*unit f) = 4 := by
  have m := unit_length (K:=K) f
  rw [RealAxis.embed,Ring.intCast_mul,Ring.intCast_ofNat,Semiring.mul_assoc]
  change 4*step K f (shiftBy f) = _
  rw [m,Semiring.mul_one]

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] in
theorem old_point (f : Formula) (b : Bool) : origin K f b = probePoint f (D K f) (tip f b) := by
  funext i
  apply each (P:=fun i => origin K f b i = probePoint f (D K f) (tip f b) i) _ _ _ i <;> cases b <;> rfl

theorem edge_anchor (f : Formula) : Anchor f (edgeK f) := by
  have := scale_mod f.n
  unfold Anchor edgeK; omega

theorem halo_start (f : Formula) : Halo f (edgeK f-2) ∧ Halo f (pinK f) := by
  have := scale_mod f.n
  unfold Halo pinK edgeK; omega

theorem halo_finite (a : Halo f k) : FiniteRank (format f) (anchorRank f k) := by
  have nonneg (i : Nat) : 0 ≤ block f i := Int.mul_nonneg (by omega) (Int.le_of_lt (ticks_pos f))
  have := nonneg (baseExp f); have := nonneg (exponent f.n)
  have := a.bounds; have := tick_size f
  unfold FiniteRank
  rw [last_rank]; unfold anchorRank; omega

theorem halo_step (a : Halo f k) (v : Halo f (k+1)) :
    Y K f (k+1) = Y K f k+2 ∧
    RealAxis.wall (D K f) (format f) (anchorRank f k) = Y K f k + 1 := by
  have h := halo_val v
  have u := halo_val a
  rw [anchor_rank_step] at h
  let r := anchorRank f k
  have mid : Rank.wall (format f) 1 r = 2*Rank.val (format f) r+unit f := by
    simp only [Rank.wall,r,Int.natCast_one,Int.mul_one,h,u]
    grind
  have jump : 2*Rank.val (format f) (r+1) = 2*Rank.val (format f) r+unit f+unit f := by
    unfold r
    rw [h,u]; grind
  have unit1 : RealAxis.embed (D K f) (unit f) = 1 := unit_length f
  simp only [Y,C,anchor_rank_step,RealAxis.centre,RealAxis.wall]
  rw [jump,mid]
  simp only [RealAxis.embed_add,unit1]
  grind

theorem gap_edge (f : Formula) : edgeY K f = pinY K f + 2 := by
  have a := (halo_start f).2
  have b := halo (edge_anchor f)
  have e : pinK f + 1 = edgeK f := by unfold pinK; omega
  have h := (halo_step (K:=K) a (by rwa [e])).1
  rwa [e] at h

theorem old_above (f : Formula) : edgeY K f ≤ oldY K f := by
  apply (center_le (pos K f) _ _ _).mpr
  unfold anchorRank edgeK probeK; omega



variable {y : K}

theorem pin_walls (f : Formula) :
    RealAxis.wall (D K f) (format f) (anchorRank f (pinK f)-1) = pinY K f-1 ∧
    RealAxis.wall (D K f) (format f) (anchorRank f (pinK f)) = pinY K f+1 := by
  obtain ⟨a,b⟩ := halo_start f
  have v := halo_step (K:=K) a (by rw [show edgeK f-2+1=pinK f by unfold pinK; omega]; exact b)
  rw [show edgeK f-2+1=pinK f by unfold pinK; omega] at v
  have h := halo_step (K:=K) b (by rw [show pinK f+1=edgeK f by unfold pinK; omega]; exact halo (edge_anchor f))
  rw [show anchorRank f (pinK f)-1=anchorRank f (edgeK f-2) by unfold anchorRank pinK; omega]
  unfold pinY; grind

theorem pin_cell (f : Formula) :
    RealAxis.Cell (D K f) (format f) (anchorRank f (pinK f)) y ↔
      pinY K f-1 < y ∧ y < pinY K f+1 := by
  have odd : ¬ Rank.even (format f) (anchorRank f (pinK f)) := by
    have := scale_mod f.n
    have := tick_mod f
    have := block_even f (baseExp f)
    rw [Rank.parity]; unfold anchorRank pinK edgeK; omega
  obtain ⟨l,h⟩ := pin_walls (K:=K) f
  simp [RealAxis.Cell,l,h,odd]

theorem edge_cells (f : Formula) (a : pinY K f+1 ≤ y) (h : y ≤ edgeY K f) :
    RealAxis.Cell (D K f) (format f) (anchorRank f (edgeK f)) y := by
  have even : Rank.even (format f) (anchorRank f (edgeK f)) := by
    have := scale_mod f.n
    have := tick_mod f
    have := block_even f (baseExp f)
    rw [Rank.parity]; unfold anchorRank edgeK; omega
  have left := (pin_walls (K:=K) f).2
  rw [show anchorRank f (pinK f) = anchorRank f (edgeK f)-1 by unfold anchorRank pinK; omega] at left
  have right := (RealAxis.around (pos K f) (format f) (anchorRank f (edgeK f))).2
  change edgeY K f+D K f ≤ _ at right
  have := pos K f
  unfold RealAxis.Cell
  grind

theorem first_wall (f : Formula) :
    RealAxis.Cell (D K f) (format f) (anchorRank f (edgeK f-2)) (pinY K f-1) := by
  have even : Rank.even (format f) (anchorRank f (edgeK f-2)) := by
    have := scale_mod f.n
    have := tick_mod f
    have := block_even f (baseExp f)
    rw [Rank.parity]; unfold anchorRank edgeK; omega
  have right := (pin_walls (K:=K) f).1
  rw [show anchorRank f (pinK f)-1 = anchorRank f (edgeK f-2) by unfold anchorRank pinK; omega] at right
  have left := RealAxis.skips (i:=anchorRank f (edgeK f-2)-1) (j:=anchorRank f (edgeK f-2))
    (pos K f) (format f) (by omega)
  exact ⟨.inl (by grind),.inr ⟨right.symm,even⟩⟩

theorem old_top (f : Formula) :
    Cut f 0 (anchorRank f (probeK f)) (oldY K f+1) := by
  obtain ⟨l,a,_⟩ := first_anchor f
  refine live_slot (t:=shiftBy f) a l ?_ ?_ <;> rw [unit_length] <;>
    change _ ≤ _ <;> simp only [oldY,Y,C,D] <;> grind

theorem halo_cells (f : Formula) (a : pinY K f-1 ≤ y) (h : y ≤ oldY K f+1) :
    ∃ k, edgeK f-2 ≤ k ∧ k ≤ probeK f ∧ Halo f k ∧
      RealAxis.Cell (D K f) (format f) (anchorRank f k) y := by
  have low := first_wall (K:=K) f
  have hi := (old_top (K:=K) f).2
  obtain ⟨r,l,u,m⟩ := span_cell (δ:=D K f) (F:=format f) (y:=y)
    (i:=anchorRank f (edgeK f-2)) (j:=anchorRank f (probeK f))
    (by unfold anchorRank probeK edgeK; omega) (by have := low.1; grind) (by have := hi.2; grind)
  let k := r - (block f (baseExp f)+ticks f)
  have eq : anchorRank f k=r := by unfold k anchorRank; omega
  rw [← eq] at m
  have := (first_anchor f).2.1
  unfold Anchor at this
  unfold anchorRank at l u eq
  exact ⟨k,by omega,by omega,by unfold Halo; omega,m⟩

end Endpoint
end Rails
end Unified
