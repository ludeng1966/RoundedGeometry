import Unified.Granularity
import Reduction

/-! Every input axis of the reduction remains outside the low bins.
Consequently the physical spacing is controlled by prec+1. -/
open Lean.Grind Std
namespace Unified
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
open RN Wiring Wiring.Frame Margin
namespace Rails
variable {f : Formula} {t : Nat} {e : K}
open Pillar
attribute [local instance] Semiring.natCast Ring.intCast

theorem occupied (f : Formula) (i : Fin 3) {k : Int} (l : first f i ≤ k) (h : k ≤ last f i) :
    Rank.B (format f) * (baseExp f+1) ≤ k.natAbs := by
  have eq : ((Rank.B (format f) * (baseExp f+1) : Nat) : Int) =
      block f (baseExp f) + ticks f := by
    rw [Int.natCast_mul,base_eq,Int.natCast_succ,Int.mul_add,Int.mul_one,Int.mul_comm]
    rfl
  have m := tick_size f
  have r := scale_mod f.n
  have b : block f 2 = 2*ticks f := rfl
  rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl <;>
    simp [first,last,coords,triple,anchorRank,rank,xHi,zInput] at l h <;> omega

theorem granular (f : Formula) (i : Fin 3) :
    Granular (format f) (first f i) (last f i) (unit f) :=
  fun k l h => bin_multiple (format f) (baseExp f) k (occupied f i l h)

theorem shifted_granular (f : Formula) (t : Nat) (i : Fin 3) :
    Granular (shifted f t) (first f i) (last f i) (unit f) := by
  intro k a b
  rw [shifted_val]
  exact granular f i k a b

def step (K : Type) [Field K] (f : Formula) (t : Nat) :=
  RealAxis.embed (delta K f t) (unit f)

theorem step_eq (f : Formula) (t : Nat) :
    step K f t = (2:K)^t / (2:K)^(prec f + 1) := by
  have sum : denomExp f = baseExp f + (prec f+1) := by unfold denomExp baseExp; omega
  have a := power_pos (K:=K) (baseExp f)
  have b := power_pos (K:=K) (prec f+1)
  rw [step,RealAxis.embed,unit,pow2,Ring.intCast_pow,Ring.intCast_ofNat,delta,sum,
    Semiring.pow_add]
  apply cancel_mul (OrderedRing.mul_pos a b)
  rw [Semiring.mul_assoc,Field.div_mul_cancel (by have := OrderedRing.mul_pos a b; grind),
    CommSemiring.mul_comm ((2:K)^(baseExp f)) ((2:K)^(prec f+1)),← Semiring.mul_assoc,
    Field.div_mul_cancel (by grind)]
  exact CommSemiring.mul_comm _ _

theorem scale_clear (f : Formula) (z : Nat) :
    step K f (prec f+1+z) = (2:K)^z := by
  rw [step_eq,Nat.add_comm,Semiring.pow_add,Field.div_eq_mul_inv,Semiring.mul_assoc,
    Field.mul_inv_cancel (by have := power_pos (K:=K) (prec f+1); grind),Semiring.mul_one]

theorem channel_width (f : Formula) (t : Nat) (ws : List Word) (h : 2*e < step K f t) :
    (cells f (delta K f t)).Thick (Allowed f ws) e := by
  intro p a i
  have r := range_iff.mpr a.1 i
  have v := granular_width (delta_pos K f t) (granular f i) (Frame.unit_pos f)
    (strict_ranges f i) r.1 r.2
  simp only [cells]
  unfold step at h
  grind

theorem probe_width {p : Site} (h : 2*e < step K f t) (he : 0 ≤ e)
    (u : p=start f ∨ p=stop f) :
    (cells f (delta K f t)).Room p (probePoint f (delta K f t) p) e := by
  intro i
  have r := probe_strict f p u i
  have v := granular_room (delta_pos K f t) (granular f i) (Frame.unit_pos f) r.1 r.2
  simp only [cells,probePoint]
  unfold step at h
  grind

end Rails
end Unified
