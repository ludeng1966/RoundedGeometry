import CriticalLayers.OrthantGrid

/-! Paths with both endpoints in the all-positive box see only the
chosen copy. Project that box to the base, and send every other
box to the first endpoint. The resulting map is relatively continuous. -/
open Lean.Grind Std RN Unified
namespace CriticalLayers.Profile.Orthant
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
variable {d k n : Nat}
variable {x y : VecD K (k+d)} {p q : VecD K d} {u v : VecD K k} {a r : K}
variable [DecidableLT K]
variable {A : Address k → VecD K d → Prop} {b c : Address k}


def axis (k : Nat) (a : K) : VecD K k := fun _ => 2*a
def embedPin (k : Nat) (a : K) (p : VecD K d) := join (axis k a) p
def zeroTag (k : Nat) : Address k := fun _ => false

@[simp] theorem shift_zero (b : Address k) : shift b (zeroTag k) = b := by
  funext i; exact Bool.xor_false _

theorem fixed (pos : 0 < a) : address (axis k a) = zeroTag k := by
  funext i; simp [address,axis,zeroTag]; grind

theorem stay (pos : 0 < a) (h : band a u) (near : BallD u a v) :
    address v = address u := by
  funext i
  apply Bool.eq_iff_iff.mpr
  simp only [address,decide_eq_true_iff]
  have := h i
  have := near i
  grind

theorem at_axis (pos : 0 < a) (small : r ≤ a) (m : ClosedBallD (axis k a) r u) :
    band a u ∧ address u = zeroTag k := by
  have bounds (i : Fin k) : a ≤ u i ∧ u i ≤ 3*a := by
    have l := m i
    simp only [axis] at l
    grind
  refine ⟨fun i => by have := bounds i; grind,?_⟩
  funext i
  have := bounds i
  simp [address,zeroTag]; grind

theorem lift_margin (pos : 0 < a) (small : r ≤ a) (m : SafeMargin (A b) r p) :
    SafeMargin (region a A b) r (embedPin k a p) := by
  intro y near
  rw [embedPin,cube_iff,tag_join,point_join] at near
  obtain ⟨h,z⟩ := at_axis pos small near.1
  refine ⟨h,?_⟩
  rw [z,shift_zero]
  exact m _ near.2

theorem lower_margin (nr : 0 ≤ r) (m : SafeMargin (region a A b) r x)
    (z : address (tag x) = zeroTag k) : SafeMargin (A b) r (point x) := by
  intro y near
  have ball : ClosedBallD x r (join (tag x) y) := by
    rw [cube_iff,tag_join,point_join]
    exact ⟨fun _ => by grind, near⟩
  have h := (m _ ball).2
  rwa [tag_join,point_join,z,shift_zero] at h

theorem lift_arc (pos : 0 < a) (small : r ≤ a) (h : ArcD (SafeMargin (A b) r) p q) :
    ArcD (SafeMargin (region a A b) r) (embedPin k a p) (embedPin k a q) := by
  obtain ⟨f,rfl,rfl,ok,v⟩ := h
  refine ⟨fun t => embedPin k a (f t),rfl,rfl,fun t l u => lift_margin pos small (ok t l u),?_⟩
  intro t l u e he
  obtain ⟨δ,hδ,m⟩ := v t l u e he
  refine ⟨δ,hδ,?_⟩
  intro w j i s z
  simp only [embedPin,open_iff,tag_join,point_join]
  exact ⟨fun _ => by grind,m w j i s z⟩

open Classical in
noncomputable def project (p : VecD K d) (x : VecD K (k+d)) : VecD K d :=
  if address (tag x) = zeroTag k then point x else p

theorem lower_arc (pos : 0 < a) (nr : 0 ≤ r)
    (h : ArcD (SafeMargin (region a A b) r) (embedPin k a p) (embedPin k a q)) :
    ArcD (SafeMargin (A b) r) p q := by
  classical
  have anchor : SafeMargin (A b) r p := by
    have w := lower_margin nr h.ends.1 (by rw [embedPin,tag_join,fixed pos])
    rwa [embedPin,point_join] at w
  have right (z : VecD K d) : project p (embedPin k a z) = z := by
    simp only [project,embedPin,tag_join,fixed pos,ite_true,point_join]
  obtain ⟨f,p0,q1,ok,v⟩ := h
  refine ⟨fun t => project p (f t),by simp only [p0,right],by simp only [q1,right],?_,?_⟩
  · intro t l u
    simp only [project]
    split
    · next h => exact lower_margin nr (ok t l u) h
    exact anchor
  intro t l u e he
  obtain ⟨η,m,la,le⟩ : ∃ η, 0 < η ∧ η ≤ a ∧ η ≤ e := by
    by_cases k : a ≤ e
    · exact ⟨a,by grind⟩
    exact ⟨e,by grind⟩
  obtain ⟨δ,hδ,w⟩ := v t l u η m
  have zone : band a (tag (f t)) := ((ok t l u) _ (fun _ => by grind)).1
  refine ⟨δ,hδ,?_⟩
  intro s i j h g
  obtain ⟨near,base⟩ := open_iff.mp (w s i j h g)
  have eq := stay pos zone (v:=tag (f s)) (fun z => by have := near z; grind)
  simp only [project,eq]
  split
  · exact fun z => by have := base z; grind
  exact fun _ => by grind

end CriticalLayers.Profile.Orthant
