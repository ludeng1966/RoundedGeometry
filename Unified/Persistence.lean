import Unified.Isotopy

/-! Inside a regular interval, the *inclusion* of the smaller set into
the larger one is a homotopy equivalence.  This controls which component
survives, a stronger conclusion than equality of two component counts. -/
open Lean.Grind Std
namespace Unified
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
open RN Wiring
variable {d : Nat}

open Margin
namespace Filtration
variable {S T : VecD K d → Prop} {W : CutsD K d} {p q : VecD K d}
variable {s t u r : K} {n : Nat}

structure Family (W : CutsD K d) (A : K → VecD K d → Prop) : Prop where
  grid : ∀ u, 0 < u → OnGrid (shiftedD W u) (A u)
  down : ∀ {a b}, 0 < a → a ≤ b → ∀ x, A b x → A a x
  move : ∀ {a b}, 0 < a → 0 < b → AlignedD W a b → ∀ x, A a x → A b (motionD W a b x)

theorem closed_family (g : OnGrid W S) : Family W (SafeMargin S) := by
  refine ⟨fun _ h => g.closed_grid (by grind),?_,fun {_ _} _ _ m _ => m.closed g (by grind)⟩
  intro _ _ _ le _ h y hy
  exact h y fun i => by have := hy i; grind

theorem erode_family (g : OnGrid W S) (σ : Bool) : Family W (Erode S σ) := by
  cases σ
  · exact closed_family g
  exact closed_family g.interior

theorem limit_family (g : OnGrid W S) : Family W (SafeOpenD S) := by
  refine ⟨fun _ h => g.open_grid h,?_,fun {_ _} a _ m _ => m.opened g a⟩
  intro _ _ _ le _ h y hy
  exact h y fun i => by have := hy i; grind

variable {A : K → VecD K d → Prop}

structure Inclusion (s t : K) (S T : VecD K d → Prop) (F : VecD K d → VecD K d) : Prop where
  sub : ∀ x, T x → S x
  forward : ∀ x, S x → T (F x)
  cont : ContinuousD F
  lower : Homotopy s t S S id F
  upper : Homotopy s t T T F id

theorem Regular.equivalence (h : Regular W s t) (a : Family W A) :
    Inclusion s t (A s) (A t) (motionD W s t) := by
  have ps := h.positive
  have le := h.ordered
  have pt : 0 < t := by grind
  have m := h.endpoints
  refine ⟨a.down ps le,a.move ps pt m,m.continuous,?_,?_⟩
  · refine ⟨motionD W s,h.target (by grind) le,?_,?_,?_⟩
    · exact funext (motion_idD W s)
    · rfl
    intro u l k x sx
    exact a.down ps l _ (a.move ps (by grind) (h.align (by grind) le l k) x sx)
  refine ⟨fun u => motionD W u t,h.source le (by grind),rfl,funext (motion_idD W t),?_⟩
  intro u l k x sx
  exact a.move (by grind) pt (h.align l k le (by grind)) x (a.down (by grind) k x sx)

variable {F : VecD K d → VecD K d}

theorem Inclusion.fixed (h : Inclusion s t S T F) (le : s ≤ t) (x : T p) (y : T q) :
    ArcD S p q ↔ ArcD T p q := by
  exact ⟨fun w => ((h.upper.arc le x).rev.join (w.image h.cont h.forward)).join
    (h.upper.arc le y),fun w => w.mono h.sub⟩

theorem Inclusion.meets (h : Inclusion s t S T F) (le : s ≤ t) (x : S p) :
    ∃ q, T q ∧ ArcD S p q :=
  ⟨F p,h.forward p x,h.lower.arc le x⟩

theorem Inclusion.components (h : Inclusion s t S T F) (le : s ≤ t)
    (complete : CompleteD K) {U V : CutsD K d} (a : OnGrid U S) (b : OnGrid V T)
    (x : T p) (y : T q) : SameComponentD S p q ↔ SameComponentD T p q := by
  rw [a.connected_iff_poly complete,b.connected_iff_poly complete,
    ← a.arc_iff_poly complete,← b.arc_iff_poly complete,h.fixed le x y]

/-- Same component representatives at both levels may be chosen in T. -/
theorem Inclusion.reps (h : Inclusion s t S T F) (le : s ≤ t)
    (complete : CompleteD K) {U V : CutsD K d} (a : OnGrid U S) (b : OnGrid V T)
    {L : List (VecD K d)} (z : Reps T (SameComponentD T) L) :
    Reps S (SameComponentD S) L := by
  refine ⟨fun x m => h.sub x (z.inside _ m),?_,?_⟩
  · intro x sx
    obtain ⟨y,m,w⟩ := h.meets le sx
    obtain ⟨u,v,j⟩ := z.covers y m
    exact ⟨u,v,(w.same complete).trans ((h.components le complete a b m (z.inside u v)).mpr j)⟩
  exact z.distinct.imp_of_mem fun x y e r =>
    e ((h.components le complete a b (z.inside _ x) (z.inside _ y)).mp r)

theorem Regular.counts (h : Regular W s t) (complete : CompleteD K)
    (a : Family W A) : Components (A s) n ↔ Components (A t) n := by
  have ps := h.positive
  have le := h.ordered
  have gs := a.grid s ps
  have gt := a.grid t (by grind)
  have I := h.equivalence a
  constructor
  · intro r
    apply r.transport (componentClasses _) (motionD W s t) I.forward
    · intro x y sx sy
      rw [← I.components le complete gs gt (I.forward _ sx) (I.forward _ sy)]
      have m := (I.lower.arc le sx).same complete
      have v := (I.lower.arc le sy).same complete
      exact ⟨fun b => (m.trans b).trans v.flipped,fun b => (m.flipped.trans b).trans v⟩
    intro z tz
    exact ⟨z,I.sub z tz,(I.upper.arc le tz).rev.same complete⟩
  rintro ⟨l,z,k⟩
  exact ⟨l,I.reps le complete gs gt z,k⟩

end Filtration
end Unified
