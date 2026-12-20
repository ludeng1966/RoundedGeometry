import CriticalLayers.RelativeMotion

/-! A single, compatible family of nearest point selections, with exact
speed along every trajectory. The only decisions on K use classical logic. -/
open Lean.Grind Std RN Unified
namespace CriticalLayers
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
variable {d : Nat}
open Unified.Filtration
variable {S T U : VecD K d → Prop} {W : CutsD K d} {p q x y : VecD K d}
variable {a b r s t u v e : K} {c : VecD K d → K}

open Classical in
noncomputable def raised (s v : K) : K := if s < v then v else s

noncomputable def push (W : CutsD K d) (c : VecD K d → K) (v : K) (x : VecD K d) :=
  motionD W (c x) (raised (c x) v) x

theorem raised_spec (s u : K) : s ≤ raised s u ∧ u ≤ raised s u ∧
    (raised s u = s ∨ raised s u = u) := by unfold raised; split <;> grind

theorem push_fixed (W : CutsD K d) (h : v ≤ c x) : push W c v x = x := by
  rw [push,show raised (c x) v = c x by unfold raised; split <;> grind,motion_idD]

theorem push_move (W : CutsD K d) (h : c x ≤ v) : push W c v x = motionD W (c x) v x := by
  rw [push,show raised (c x) v = v by unfold raised; split <;> grind]

theorem push_displacement (W : CutsD K d) (c : VecD K d → K) (v : K) (x : VecD K d) :
    ClosedBallD x (raised (c x) v - c x) (push W c v x) :=
  motion_bound W x (raised_spec _ _).1

theorem push_joint (g : Gap W a b) (f : FieldOf S c) :
    JointOn a b (fun x => a < c x) (push W c) := by
  intro u l h x hx ρ pos
  by_cases move : c x < u
  · obtain ⟨z,hz,j⟩ := motion_endpoint_joint g hx (by grind) l h x ρ pos
    obtain ⟨e,he,_,_⟩ := small hz (by grind : 0 < (u-c x)/3)
    refine ⟨e,he,?_⟩
    intro v _ vh lo hi y hy near
    have := f.field_continuous he near
    rw [push_move W (by grind : c x ≤ u),push_move W (by grind : c y ≤ v)]
    exact j _ hy (by grind) (by grind) (by grind) v (by grind) (by grind) y
      (fun i => by have := near i; grind)
  refine ⟨ρ/4,by grind,?_⟩
  intro v _ _ _ _ y _ near i
  rw [push_fixed W (by grind : u ≤ c x)]
  have := f.field_continuous (by grind) near
  have := near i
  have := push_displacement W c v y i
  have := raised_spec (c y) v
  grind

/-- Even at a closing gap the limit height is reached. If its value
were too small, one interior target between the midpoint and the end
would violate the Lipschitz bound. -/
theorem motion_height (g : Gap W a b) (grid : OnGrid W S) (f : FieldOf S c)
    (hx : a < c x) (lo : c x ≤ v) (hi : v ≤ b) :
    c (motionD W (c x) v x) = v := by
  have n := g.nonneg
  have L := f.lip (by grind : 0 ≤ v-c x) (motion_bound W x lo)
  let y := motionD W (c x) v x
  by_cases ok : v ≤ c y
  · unfold y at ok
    grind
  change c x - c y ≤ v-c x ∧ c y - c x ≤ v-c x at L
  let w := (v+(v+c y)/2)/2
  have cw : c x < w := by unfold w; grind
  have wv : w < v := by unfold w; grind
  have A := align_inside g hx (by grind) (by grind : a < w) (by grind)
  have safe : SafeOpenD S (c x) x := (f.limit_iff (by grind)).mpr (by grind)
  have lower := (f.limit_iff (by grind : 0 < w)).mp (A.opened grid (by grind) safe)
  have B : ClosedBallD (motionD W (c x) w x) (v-w) y :=
    motion_target_bound W _ _ (by grind) (by grind)
  have := f.lip (by grind) B
  have : c y < 2*w-v := by unfold w; grind
  grind

theorem push_height (g : Gap W a b) (grid : OnGrid W S) (f : FieldOf S c)
    (hx : a < c x) (hi : v ≤ b) :
    c (push W c v x) = raised (c x) v := by
  by_cases h : c x ≤ v
  · rw [push_move W h,motion_height g grid f hx h hi]
    unfold raised; split <;> grind
  rw [push_fixed W (by grind : v ≤ c x)]
  unfold raised; split <;> grind

/-- This formulation characterizes the norm by all nonnegative radii. -/
theorem push_distance (g : Gap W a b) (grid : OnGrid W S) (f : FieldOf S c)
    (hx : a < c x) (uv : u ≤ v) (hi : v ≤ b) (ne : 0 ≤ e) :
    ClosedBallD (push W c u x) e (push W c v x) ↔ raised (c x) v - raised (c x) u ≤ e := by
  constructor
  · intro m
    have := (f.lip ne m).2
    rwa [push_height g grid f hx hi,push_height g grid f hx (by grind : u ≤ b)] at this
  intro le
  have := raised_spec (c x) u
  have := raised_spec (c x) v
  exact motion_target_bound W _ x (by grind) (by grind)

theorem push_comp (g : Gap W a b) (grid : OnGrid W S) (f : FieldOf S c)
    (hx : a < c x) (uv : u ≤ v) (hi : v ≤ b) :
    push W c v (push W c u x) = push W c v x ∧
    push W c u (push W c v x) = push W c v x := by
  constructor
  · by_cases h : u ≤ c x
    · rw [push_fixed W h]
    have up : c (push W c u x) = u := by
      rw [push_height g grid f hx (by grind : u ≤ b)]
      unfold raised; split <;> grind
    by_cases eq : u = v
    · subst v
      exact push_fixed W (by grind)
    rw [push_move W (by grind : c (push W c u x) ≤ v),up,
      push_move W (by grind : c x ≤ u),push_move W (by grind : c x ≤ v)]
    exact motion_to_endpoint_comp (align_inside g hx (by grind) (by grind) (by grind))
      (align_inside g (by grind) (by grind) (by grind) (by grind)) x
  apply push_fixed
  rw [push_height g grid f hx hi]
  have := raised_spec (c x) v
  grind

theorem push_line (W : CutsD K d) (h : c x ≤ b) (l : 0 ≤ t) :
    push W c (c x+t*(b-c x)) x = affineD x (push W c b x) t := by
  have := OrderedRing.mul_nonneg l (show 0 ≤ b-c x by grind)
  rw [push_move W (by grind : c x ≤ c x+t*(b-c x)),push_move W h,
    motion_target_affine,motion_idD]

end CriticalLayers
