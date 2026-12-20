import Unified.PromiseModel

/-! Three segments below 1, two attachments to the original probes
at 1, and a formula-independent upper bound coming from the same pins. -/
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

variable {a d : VecD K 3}

def Landing (f : Formula) (b : Bool) (a : VecD K 3) :=
  pinY K f ≤ a 0 ∧ a 0 ≤ oldY K f ∧
  L K f+1 ≤ a 1 ∧ a 1 ≤ X K f ∧ a 2=Z K f b

def turn (K : Type) [Field K] (f : Formula) (b : Bool) : VecD K 3 :=
  triple (pinY K f) (L K f+1) (Z K f b)

theorem pin_below (f : Formula) : pinY K f ≤ oldY K f := by
  have := gap_edge (K:=K) f; have := old_above (K:=K) f; grind

theorem pin_land (f : Formula) (b : Bool) : Landing f b (pin K f b) :=
  ⟨le_refl _,pin_below f,by change L K f+1 ≤ X K f; have := x_space (K:=K) f; grind,le_refl _,rfl⟩

theorem origin_land (f : Formula) (b : Bool) : Landing f b (origin K f b) :=
  ⟨pin_below f,le_refl _,by change L K f+1 ≤ X K f; have := x_space (K:=K) f; grind,le_refl _,rfl⟩

theorem turn_land (f : Formula) (b : Bool) : Landing f b (turn K f b) :=
  ⟨le_refl _,pin_below f,le_refl _,by change L K f+1 ≤ X K f; have := x_space (K:=K) f; grind,rfl⟩

theorem landing_path (u : Landing f b a) (v : Landing f b d) :
    PolyD (SafeMargin (Raw f) 1) a d := by
  refine .leg ?_
  intro s l h w ball
  have m := between_line a d l h
  have y := m 0; have x := m 1; have z := m 2
  have wy := ball 0; have wx := ball 1; have wz := ball 2
  unfold Landing at u v
  apply lead_raw b <;> grind

theorem attachment (f : Formula) (b : Bool) :
    ArcD (SafeMargin (Raw f) 1) (pin K f b) (origin K f b) :=
  (landing_path (pin_land f b) (origin_land f b)).arc

theorem turn_path (f : Formula) (h : e < 1) :
    ArcD (SafeMargin (Raw f) e) (pin K f false) (pin K f true) := by
  have arm (b : Bool) : ArcD (SafeMargin (Raw f) e) (pin K f b) (turn K f b) :=
    (landing_path (pin_land f b) (turn_land f b)).arc.down (by grind)
  have mid : PolyD (SafeMargin (Raw f) e) (turn K f false) (turn K f true) := by
    refine .leg ?_
    intro s l u w ball
    have m := between_line (turn K f false) (turn K f true) l u
    have y := m 0; have x := m 1; have z := m 2
    have wy := ball 0; have wx := ball 1; have wz := ball 2
    let a := affineD (turn K f false) (turn K f true) s
    have gy : a 0 = pinY K f := by
      change (pinY K f ≤ a 0 ∧ a 0 ≤ pinY K f) ∨ (pinY K f ≤ a 0 ∧ a 0 ≤ pinY K f) at y
      grind
    have gx : a 1 = L K f+1 := by
      change (L K f+1 ≤ a 1 ∧ a 1 ≤ L K f+1) ∨ (L K f+1 ≤ a 1 ∧ a 1 ≤ L K f+1) at x
      grind
    have gz : Z K f false ≤ a 2 ∧ a 2 ≤ Z K f true := by
      change (Z K f false ≤ a 2 ∧ a 2 ≤ Z K f true) ∨ (Z K f true ≤ a 2 ∧ a 2 ≤ Z K f false) at z
      have := z_space (K:=K) f
      grind
    exact shaft_raw (by grind) (by grind) (by grind) (by grind) (by grind) (by grind)
  exact ((arm false).join mid.arc).join (arm true).rev

theorem margin_lower (s : SafeMargin (Raw f) e a) (h : 0 ≤ e) :
    pinY K f-1+e ≤ a 0 := by
  let w := triple (a 0-e) (a 1) (a 2)
  have ball : ClosedBallD a e w := by
    refine each (P:=fun i => a i-e ≤ w i ∧ w i ≤ a i+e) ?_ ?_ ?_ <;>
      simp [w,triple] <;> grind
  have lo : pinY K f-1 ≤ a 0-e := (s w ball).1.1.1
  grind

theorem pin_bound (h : 0 ≤ e) (s : SafeMargin (Raw f) e (pin K f b)) : e ≤ 1 := by
  have m : pinY K f-1+e ≤ pinY K f := margin_lower s h
  grind


end Endpoint
end Rails
end Unified
