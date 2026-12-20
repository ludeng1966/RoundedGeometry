import Unified.Separation

/-! A point on each live slice whose whole closed cube at the endpoint
radius lies in that one occupied product. At the two lateral clip
boundaries the midpoint of the clipped interval replaces the rank center. -/
open Lean.Grind Std
namespace Unified
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
open RN Wiring Wiring.Frame Margin
namespace Rails
variable {f : Formula} {t : Nat} {e : K}
open Pillar
attribute [local instance] Semiring.natCast Ring.intCast
variable {p q : Site} {k l x z : Int} {j : Nat} {v : Port}

theorem side_granular (f : Formula) (i : Fin 3) (ne : i ≠ 0) :
    Granular (format f) (first f i) (last f i) (4 * unit f) := by
  intro k a b
  have m := tick_size f
  have eq : ((Rank.B (format f) * (baseExp f+2+1) : Nat) : Int) =
      block f (baseExp f) + 3*ticks f := by
    rw [Int.natCast_mul,base_eq,Int.natCast_succ,Int.natCast_add]
    unfold Frame.block; grind
  have z : block f 2 = 2*ticks f := rfl
  have lower : Rank.B (format f) * (baseExp f+2+1) ≤ k.natAbs := by
    rcases (show i=1 ∨ i=2 by omega) with rfl|rfl <;>
      simp [last,coords,triple,rank,xHi,zInput] at b <;> omega
  have v := bin_multiple (format f) (baseExp f+2) k lower
  rw [Int.pow_add,Int.mul_comm,show (2:Int)^2=4 by decide] at v
  exact v

def place (K : Type) [Field K] (f : Formula) (t : Nat) (i : Fin 3) (r : Int) : K :=
  let D := delta K f t
  let F := format f
  if r = first f i ∨ r = last f i then
    (RealAxis.lower D F (first f i) r + RealAxis.upper D F (last f i) r)/2
  else RealAxis.centre D F r

def core (K : Type) [Field K] (f : Formula) (t : Nat) (p : Site) : VecD K 3 :=
  fun i => place K f t i (coords f p i)

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] in
theorem core_probe (f : Formula) (t : Nat) (u : p=start f ∨ p=stop f) :
    core K f t p = probePoint f (delta K f t) p := by
  funext i
  have := probe_strict f p u i
  rw [core,place]
  simp only [ite_eq_right (show ¬(coords f p i = first f i ∨ coords f p i = last f i) by omega)]
  rfl

theorem side_room (K : Type) [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K]
    [Field K] [OrderedRing K] (f : Formula) (t : Nat) {i : Fin 3} (ne : i ≠ 0)
    (a : first f i ≤ k) (b : k ≤ last f i) :
    RealAxis.lower (delta K f t) (format f) (first f i) k + step K f t < place K f t i k ∧
    place K f t i k + step K f t < RealAxis.upper (delta K f t) (format f) (last f i) k := by
  have d := delta_pos K f t
  have g := side_granular f i ne
  have h : 0 < 4 * unit f := by have := Frame.unit_pos f; omega
  have m : RealAxis.embed (delta K f t) (4*unit f) = 4*step K f t := by
    rw [step,RealAxis.embed,RealAxis.embed,Ring.intCast_mul,Ring.intCast_ofNat,Semiring.mul_assoc]
  have := step_pos K f t
  simp only [place]
  split
  · have w := granular_width d g h (strict_ranges f i) a b
    rw [m] at w
    grind
  have s := granular_room (i:=k) d g h (by omega) (by omega)
  rw [m] at s
  grind

theorem core_slot (o : Occupied (geom f) p) (b : Live p.k)
    {i : Fin 3} {y : K} (l : core K f t p i - step K f t ≤ y)
    (h : y ≤ core K f t p i + step K f t) :
    (cells f (delta K f t)).slot p i y := by
  by_cases z : i=0
  · subst i
    have a := live_limits o.anchor b
    have eq : core K f t p 0 =
        RealAxis.centre (delta K f t) (format f) (anchorRank f p.k) := by
      change place K f t 0 (anchorRank f p.k) = _
      simp only [place]
      exact ite_eq_right (by omega)
    rw [eq] at l h
    exact live_slot o.anchor b l h
  have r := range_iff.mpr (occupied_box o) i
  have w := side_room K f t z r.1 r.2
  unfold core at l h
  exact RealAxis.slot_inside (delta_pos K f t) r.1 r.2 (by grind) (by grind)

theorem core_safe (K : Type) [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K]
    [Field K] [OrderedRing K] (t : Nat) (o : Occupied (geom f) p) (b : Live p.k) :
    SafeMargin (original f K t) (step K f t) (core K f t p) :=
  fun _ w => ⟨p,o,fun i => core_slot o b (w i).1 (w i).2⟩

end Rails
end Unified
