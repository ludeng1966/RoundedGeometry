import CriticalLayers.OrthantPaths
import CriticalLayers.GridCounts

/-! Synchronized isometries, actual finite counts at each radius,
and lifting the prescribed-height spectra into the positive sign box. -/
open Lean.Grind Std RN Unified
namespace CriticalLayers.Profile.Orthant
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
variable {d k n : Nat}
variable {x y : VecD K (k+d)} {p q : VecD K d} {u v : VecD K k} {a r : K}


open Wiring Margin Quotients

variable {W : CutsD K d} {lo hi : VecD K d}

def Twin (S T : VecD K d → Prop) (c : VecD K d → K) :=
  ∃ F : VecD K d → VecD K d,
    CriticalLayers.Matches S T F F ∧ (∀ x, c (F x) = c x) ∧
    ∀ m : Mode, ∀ r : K, CriticalLayers.Matches (m.track S r) (m.track T r) F F

variable {A : Address k → VecD K d → Prop} [DecidableLT K]

theorem tower (complete : CompleteD K) (pos : 0 < a) (dim : 0 < k+d)
    (grid : ∀ j, OnGrid W (A j))
    (box : ∀ j t, A j t → InsideBoxD lo hi t)
    (shared : ∀ i j, InteriorD (A i) = InteriorD (A j)) :
    ∃ c,
      (∀ b, FieldOf (region a A b) c) ∧
      (∀ b b', Twin (region a A b) (region a A b') c) ∧
      ∀ m : Mode, ∀ t : K, 0 ≤ t → ∃ N, ∀ b, Components (m.track (region a A b) t) N := by
  let z := zeroTag k
  have bound : BoxBoundD (region a A z) := ⟨_,_,fun _ => inside box⟩
  obtain ⟨c,h⟩ := field_exists complete dim bound
  have f (b) : FieldOf (region a A b) c := transfer_field h (common_interior shared a z b)
  refine ⟨c,f,?_,?_⟩
  · intro b b'
    have u := congruent pos A b b'
    refine ⟨_,u,?_,fun m r => u.track m r⟩
    intro x
    exact (f b' _).unique (u.clearance.mp (f b x))
  intro m t nt
  have g : OnGrid (walls k a W) (region a A z) := on_grid grid
  obtain ⟨N,hN⟩ := track_count complete g m nt
  exact ⟨N,fun b => ((congruent pos A z b).track m t).counts.mp hN⟩

def copies (H : Matrix K n) (a : K) (read : Address k → Bits n) :=
  fun t => space H a (read t)

def marked (k : Nat) (a : K) (i : Fin n) :=
  embedPin k a (pins a i)

theorem represents {H : Matrix K n} {B : Bits n} {read : Address k → Bits n} {b : Address k}
    (complete : CompleteD K) (s : Scale H a) (ok : Coherent H B) (eq : read b = B) :
    Realizes H B (region a (copies H a read) b) (marked k a) := by
  have base : Realizes H B (copies H a read b) (pins a) := by
    rw [copies,eq]
    exact (realizes complete s).mpr ok
  intro t nt i j
  constructor
  · exact fun h => (base t nt i j).mp (lower_arc s.pos nt h)
  intro h
  have small : t ≤ a := by have := h.le; have := s.high i j; grind
  exact lift_arc s.pos small ((base t nt i j).mpr h)

omit [DecidableLT K] in
theorem distinct_marks (pos : 0 < a) {i j : Fin n} (h : marked k a i = marked k a j) :
    i=j := by
  have e := congrArg (point (k:=k) (d:=n+1)) h
  simp only [marked,embedPin,point_join] at e
  exact distinct pos e

end CriticalLayers.Profile.Orthant
