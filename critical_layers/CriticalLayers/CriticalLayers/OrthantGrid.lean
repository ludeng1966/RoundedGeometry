import CriticalLayers.OrthantAxes

/-! In each sign box use a possibly different member of a grid family.
The opaque choice of endpoint is shifted by the sign vector. The
grid and clearance are common, and reflections identify the spaces. -/
open Lean.Grind Std RN Unified
namespace CriticalLayers.Profile.Orthant
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
variable {d k n : Nat}
variable {x y : VecD K (k+d)} {p q : VecD K d} {u v : VecD K k} {a r : K}
variable [DecidableLT K]
variable {A : Address k → VecD K d → Prop} {b c : Address k}


def band (a : K) (u : VecD K k) :=
  ∀ i, -(3*a) ≤ u i ∧ u i ≤ 3*a ∧ (u i ≤ -a ∨ a ≤ u i)

def address (u : VecD K k) : Address k := fun i => decide (u i < 0)

def region (a : K) (A : Address k → VecD K d → Prop) (b : Address k) (x : VecD K (k+d)) :=
  band a (tag x) ∧ A (shift b (address (tag x))) (point x)

def walls (k : Nat) (a : K) (W : CutsD K d) : CutsD K (k+d) :=
  join (fun _ : Fin k => [-(3*a),-a,0,a,3*a]) W

omit [DecidableLT K] in
theorem flip_band (t : Address k) : band a (flip t u) ↔ band a u := by
  apply forall_congr'
  intro i
  simp only [flip]
  split <;> grind

theorem change (pos : 0 < a) (h : band a u) (b c : Address k) :
    shift c (address (flip (shift b c) u)) = shift b (address u) := by
  funext i
  have m := h i
  simp only [address,flip,shift]
  rcases Bool.eq_false_or_eq_true (b i) with l|l <;>
    rcases Bool.eq_false_or_eq_true (c i) with r|r <;> simp [l,r] <;> grind

theorem congruent (pos : 0 < a) (A : Address k → VecD K d → Prop) (b c : Address k) :
    CriticalLayers.Matches (region a A b) (region a A c) (reflect (shift b c)) (reflect (shift b c)) := by
  refine ⟨reflection ..,?_⟩
  intro x
  simp only [region,reflect,tag_join,point_join,flip_band]
  exact and_congr_right (fun h => by rw [change pos h b c])

theorem on_grid {W : CutsD K d} (h : ∀ j, OnGrid W (A j)) :
    OnGrid (walls k a W) (region a A b) := by
  intro x y same hx
  have marks (i : Fin k) : SameBand [-(3*a),-a,0,a,3*a] (tag x i) (tag y i) := by
    have t := same (i.castAdd d)
    simp only [walls,first_join] at t
    exact t
  have lower (j : Fin d) : SameBand (W j) (point x j) (point y j) := by
    have t := same (j.natAdd k)
    simp only [walls,last_join] at t
    exact t
  have e : address (tag x) = address (tag y) := by
    funext i
    apply Bool.eq_iff_iff.mpr
    rw [address,address,decide_eq_true_iff,decide_eq_true_iff]
    have u := (marks i 0 (by simp)).2
    grind
  unfold region
  rw [← e]
  refine ⟨?_,h _ _ _ lower hx.2⟩
  intro i
  obtain ⟨l,v,w⟩ := hx.1 i
  refine ⟨(marks i _ (by simp)).2.mp l,(marks i _ (by simp)).1.mp v,?_⟩
  exact w.imp ((marks i _ (by simp)).1.mp) ((marks i _ (by simp)).2.mp)

omit [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] in
theorem inside {lo hi : VecD K d} (box : ∀ t z, A t z → InsideBoxD lo hi z)
    (h : region a A b x) :
    InsideBoxD (join (fun _ : Fin k => -(3*a)) lo) (join (fun _ : Fin k => 3*a) hi) x := by
  intro i
  cases i using Fin.addCases with
  | left j =>
    rw [first_join,first_join]
    exact ⟨(h.1 j).1,(h.1 j).2.1⟩
  | right j =>
    rw [last_join,last_join]
    exact box _ _ h.2 j

theorem forget_address (shared : ∀ i j, InteriorD (A i) = InteriorD (A j))
    (h : InteriorD (region a A b) x) : region a A c x := by
  refine ⟨(interior_in h).1,interior_in ?_⟩
  rw [← shared (shift b (address (tag x))) (shift c (address (tag x)))]
  obtain ⟨e,pos,near⟩ := h
  refine ⟨e,pos,?_⟩
  intro y m
  have f : BallD x e (join (tag x) y) := by
    rw [open_iff,tag_join,point_join]
    exact ⟨fun _ => by grind,m⟩
  have w := (near _ f).2
  simp only [tag_join,point_join] at w
  exact w

theorem common_interior (shared : ∀ i j, InteriorD (A i) = InteriorD (A j)) (a : K)
    (b c : Address k) : InteriorD (region a A b) = InteriorD (region a A c) :=
  same_interior (fun _ => forget_address shared) (fun _ => forget_address shared)

end CriticalLayers.Profile.Orthant
