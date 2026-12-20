import CriticalLayers.HeightEvents

/-! No compatibility between different events is needed. Recover a
bit by querying just the event of that pair at its own height. -/
open Lean.Grind Std RN
namespace CriticalLayers.Profile
open Station FiltrationCode
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
variable {n : Nat} {H : Matrix K n} {B : Bits n} {i j k : Fin n} {r : K} {full : Bool}
variable [DecidableLE K] [DecidableLT K] [DecidableEq K]
variable {z : K × Fin n}


def on (A : Schedule H full) (r : K) (i j : Fin n) :=
  ∃ h : (r,parent H r i) ∈ events H,
    (A _ h).rel (leaderAt H r i) (leaderAt H r j)

open Classical in
noncomputable def combine (A : Schedule H full) : Bits n :=
  fun i j => decide (on A (H i j) i j)

omit [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K] in
theorem at_event (A : Schedule H full) (m : (r,parent H r i) ∈ events H) :
    on A r i j ↔ (A _ m).rel (leaderAt H r i) (leaderAt H r j) :=
  ⟨fun ⟨_,w⟩ => w,fun w => ⟨m,w⟩⟩

omit [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K] in
theorem test_bit (A : Schedule H full) (i j : Fin n) :
    combine A i j = true ↔ on A (H i j) i j := by classical exact decide_eq_true_iff

theorem own_link (A : Schedule H full) (i j : Fin n) :
    link H (combine A) (H i j) i j ↔ on A (H i j) i j := by
  simp only [link,within,test_bit]
  grind

variable (g : Good H) (A : Schedule H full)
include g

theorem local_link (m : (r,parent H r i) ∈ events H) (le : r ≤ H i j) :
    link H (combine A) r i j ↔ on A r i j := by
  by_cases e : r = H i j
  · subst r; exact own_link _ _ _
  have l : r < H i j := by grind
  have self : r < H i i := by have := g.diagonal i j; grind
  have same := (g.leaders r i j).mpr (.inr l)
  have active : on A r i j := by
    rw [at_event A m,← same]
    have alive := g.living self
    exact (A _ m).required (g.child (by grind))
      (fun h => by have := (mem_optional.mp h).2.2; dsimp only at this; grind)
  exact iff_of_true (.inl l) active

theorem combine_valid : Coherent H (combine A) := by
  constructor
  · intro r _ i j h
    have e := (g.parents r i j).mpr (.inr h.le)
    by_cases same : r = H i j
    · have m : (r,parent H r i) ∈ events H := by rw [same]; exact in_events _ _ _
      have v := (local_link g A m h.le).mp h
      have m' : (r,parent H r j) ∈ events H := by rwa [← e]
      apply (local_link g A m' (by rw [g.symm,same]; exact le_refl _)).mpr
      unfold on at *
      rw [← e]
      obtain ⟨_,w⟩ := v
      exact ⟨m,(A _ m).rev w⟩
    exact .inl (by have := h.le; rw [g.symm]; grind)
  intro r _ i j k h v
  have u := g.step h.le v.le
  by_cases same : r = H i k
  · have m : (r,parent H r i) ∈ events H := by rw [same]; exact in_events _ _ _
    have e := (g.parents r i j).mpr (.inr h.le)
    have m' : (r,parent H r j) ∈ events H := by rwa [← e]
    have l := (local_link g A m h.le).mp h
    have t := (local_link g A m' v.le).mp v
    apply (local_link g A m u).mpr
    unfold on at t
    rw [← e] at t
    obtain ⟨_,b⟩ := l
    obtain ⟨_,d⟩ := t
    exact ⟨m,(A _ m).join b d⟩
  exact .inl (by grind)

def Standard (H : Matrix K n) (full : Bool) (B : Bits n) :=
  Coherent H B ∧ (full = false → ∀ i, B i i = true)

theorem combine_standard : Standard H full (combine A) := by
  refine ⟨combine_valid g A,?_⟩
  intro f i
  rw [test_bit,at_event A (show (H i i,parent H (H i i) i) ∈ events H from in_events _ _ _)]
  exact (A _ _).required (g.child (le_refl _)) (fun h => by have := (mem_optional.mp h).2.1; grind)

end CriticalLayers.Profile
