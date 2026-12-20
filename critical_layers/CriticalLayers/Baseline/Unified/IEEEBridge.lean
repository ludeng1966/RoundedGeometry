import Unified.Overflow
import RN32Proof.SceneTest

/-! The integer wall mesh and the extended addition used by the
binary32 certificate checker have exactly the common physical semantics. -/
open Lean.Grind Std
namespace Unified
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
open RN Wiring
attribute [local instance] Semiring.natCast Ring.intCast
variable {F : Rank.Format} {x : Rat} {i j : Int}
set_option exponentiation.threshold 2048
set_option maxRecDepth 8192

theorem dyadic_unit : (RN.scale : Rat) * ((2:Rat)^1074)⁻¹ = unitOf Rat binary32 := by
  decide +kernel

theorem tick32 (i : Int) : dyadicD (K:=K) (i*RN.scale) = RealAxis.embed (unitOf K binary32) i := by
  rw [rationalLineD.units]
  have eq : dyadicD (K:=Rat) (i*RN.scale) = RealAxis.embed (unitOf Rat binary32) i := by
    unfold dyadicD RealAxis.embed
    rw [Rat.intCast_mul,Semiring.mul_assoc,dyadic_unit]
  rw [eq,lift_step,lift_unit]

theorem mesh_center (i : Int) :
    wallAxisD dyadicD (2*i) = RealAxis.centre (unitOf K binary32) binary32 i := by
  rw [wallAxisD,mesh_evenD,tick32,← code32,code_eq]
  rfl

theorem ticks_wall (i : Int) : RN.wall i = Rank.wall binary32 1 i * RN.scale := by
  rw [RN.wall,wall32,Int.mul_comm 2,Int.mul_assoc,show 2 * (RN.scale / 2) = RN.scale by decide +kernel]

theorem wall_exact (i : Int) :
    dyadicD (K:=K) (RN.wall i) = RealAxis.wall (unitOf K binary32) binary32 i := by
  rw [ticks_wall,tick32]
  rfl

theorem rank_exact (i : Int) (y : K) :
    AtRankD (wallAxisD dyadicD) i y ↔ RealAxis.Cell (unitOf K binary32) binary32 i y := by
  simp only [AtRankD,InAxis,wallAxisD,mesh_predD,mesh_wallD,wall_exact,RealAxis.Cell,Rank.parity]
  grind

theorem input_index (x : Rat) : RN.inputRankD x = Mixed.single.index x := by
  have e : takesLeftD x = left binary32 x := by
    funext k
    apply Bool.eq_iff_iff.mpr
    rw [left_iff,cut_exact,← wall_exact,takesLeftD,decide_eq_true_eq]
  rw [inputRankD,e,left,projected32]
  rfl

theorem addition_index (a b : Int) :
    extended binary32 (value binary32 a + value binary32 b) = plus (q a + q b) := by
  have s := unit_pos (K:=Rat) binary32
  have v (k : Int) : value binary32 k = (q k:Rat)*unitOf Rat binary32 := rfl
  have e : left binary32 (value binary32 a+value binary32 b) = leftOf (q a + q b) 1 := by
    funext k
    apply Bool.eq_iff_iff.mpr
    rw [left_iff,cut_exact,RealAxis.wall,RealAxis.embed,v,v,leftOf,decide_eq_true_eq,
      Int.mul_one,wall32,← Semiring.right_distrib,← Rat.intCast_add]
    have sl := (RealAxis.embed_order s (q a+q b) (Rank.wall binary32 1 k))
    unfold RealAxis.embed at sl
    rw [sl.1,sl.2]
    omega
  rw [extended,e,limit,top32]
  rfl

theorem addition_exact (a b j : Int) :
    Frame.Rounds (unitOf K binary32) binary32
      (RealAxis.centre (unitOf K binary32) binary32 a +
        RealAxis.centre (unitOf K binary32) binary32 b) j ↔
    Valid j ∧ plus (q a+q b) = j := by
  rw [← lift_value,← lift_value,rationalLineD.add,Frame.Rounds,← addition_index]
  have v : Frame.FiniteRank binary32 j ↔ Valid j := by
    rw [Frame.FiniteRank,top32]; rfl
  constructor
  · exact fun h => ⟨v.mp h.1,(extended_iff h.1).mpr h.2⟩
  exact fun h => ⟨v.mpr h.1,(extended_iff (v.mpr h.1)).mp h.2⟩

end Unified
