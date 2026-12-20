import CriticalLayers.ProfileGrid
import CriticalLayers.StationLegs

/-! Exact polygonal witnesses. In the centre plane the two high
coordinates can be changed in succession, even for a zero-width gate. -/
open Lean.Grind Std RN Unified
namespace CriticalLayers.Profile
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
variable {d n : Nat}
variable {H : Matrix K n} {B D : Bits n} {i j k : Fin n}
variable {u v r t a b : K} {x y z : VecD K (n+1)}


theorem pin_safe (s : Scale H a) (h : link H B r i i)
    (low : 0 ≤ u) (high : u ≤ 2*a) : SafeMargin (space H a B) r (pinAt a i u) := by
  have small : r < a := by have := h.le; have := s.high i i; grind
  have pos := s.pos
  intro z d
  have y := d 0
  have xx (j : Fin n) := d j.succ
  simp only [pinAt,lift_zero,lift_succ] at y xx
  have only (j : Fin n) (m : 0 ≤ z j.succ) : j=i := by
    have := xx j
    split at this <;> grind
  refine ⟨?_,⟨i,?_⟩,?_,?_⟩
  · intro v
    cases v using Fin.cases with
    | zero => grind
    | succ j => have := xx j; split at this <;> grind
  · have g := xx i
    simp only [ite_true] at g
    grind
  · intro j m
    rw [only j m]
    unfold link within at *
    grind
  intro j k ne pj pk
  exact False.elim (ne ((only j pj).trans (only k pk).symm))

theorem pin_iff (s : Scale H a) (nr : 0 ≤ r) :
    SafeMargin (space H a B) r (pins a i) ↔ link H B r i i := by
  refine ⟨?_,fun m => pin_safe s m (by have := s.pos; grind) (le_refl _)⟩
  intro h
  have atTop := h (fun k => pins a i k+r) (fun k => by grind)
  have high : 0 ≤ pins a i i.succ+r := by
    simp only [pins,pinAt,lift_succ,ite_true]; have := s.pos; grind
  have room := atTop.2.2.1 i high
  simp only [pins,pinAt,lift_zero] at room
  unfold link within at *
  grind

theorem vertical (s : Scale H a) (h : link H B r i i) :
    PolyD (SafeMargin (space H a B) r) (pins a i) (pinAt a i 0) := by
  apply PolyD.leg
  intro t low high
  let z := affineD (pins a i) (pinAt a i 0) t
  have seg := Station.segment_affine (pins a i) (pinAt a i 0) low high
  have y : 0 ≤ z 0 ∧ z 0 ≤ 2*a := by
    have y := seg 0
    simp only [pins,pinAt,lift_zero] at y
    unfold z
    simp only [pins,pinAt]
    have := s.pos
    grind
  have eq : z = pinAt a i (z 0) := by
    funext k
    cases k using Fin.cases with
    | zero => rfl
    | succ k =>
      have v := seg k.succ
      simp only [pins,pinAt,lift_succ] at v
      unfold z
      simp only [pins,pinAt,lift_succ]
      grind
  change SafeMargin _ _ z
  rw [eq]
  exact pin_safe s h y.1 y.2

def crossing (a : K) (i j : Fin n) :=
  lift 0 (fun k => if k=i ∨ k=j then 2*a else -(2*a))

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] in
theorem crossing_comm (a : K) (i j : Fin n) : crossing a i j = crossing a j i := by
  simp only [crossing,or_comm]

theorem arm (s : Scale H a) (ok : Coherent H B) (nr : 0 ≤ r) (h : link H B r i j) :
    PolyD (SafeMargin (space H a B) r) (pinAt a i 0) (crossing a i j) := by
  apply PolyD.leg
  intro t low high z d
  have seg := Station.segment_affine (pinAt a i 0) (crossing a i j) low high
  have small : r < a := by have := h.le; have := s.high i j; grind
  have pos := s.pos
  have y : -r ≤ z 0 ∧ z 0 ≤ r := by
    have v := seg 0
    have u := d 0
    simp only [pinAt,crossing,lift_zero] at v u
    grind
  have h0 (k : Fin n) := And.intro (seg k.succ) (d k.succ)
  simp only [pinAt,crossing,lift_succ] at h0
  have two (k : Fin n) (n0 : 0 ≤ z k.succ) : k=i ∨ k=j := by
    have w := h0 k
    by_cases a : k=i
    · exact .inl a
    by_cases b : k=j
    · exact .inr b
    simp only [a,b,or_self,ite_false] at w
    grind
  refine ⟨?_,⟨i,?_⟩,?_,?_⟩
  · intro v
    cases v using Fin.cases with
    | zero => grind
    | succ k =>
      have w := h0 k
      split at w <;> split at w <;> grind
  · have w := h0 i
    simp only [true_or,ite_true] at w
    grind
  · intro k _
    have := s.low k k
    exact .inl (by grind)
  intro k l ne m u
  have ki := two k m
  have li := two l u
  have e : link H B r k l := by
    have := ok.rev nr h
    grind
  exact ⟨by have := e.le; grind,within.down e y.2⟩

theorem path (s : Scale H a) (ok : Coherent H B) (nr : 0 ≤ r) (h : link H B r i j) :
    PolyD (SafeMargin (space H a B) r) (pins a i) (pins a j) := by
  have half (i j) (m : link H B r i j) :=
    (vertical s (ok.source nr m)).join (arm s ok nr m)
  have g := half j i (ok.rev nr h)
  rw [crossing_comm] at g
  exact (half i j h).join g.rev

end CriticalLayers.Profile
