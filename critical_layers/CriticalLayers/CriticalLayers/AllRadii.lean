import CriticalLayers.NestedPartitions
import CriticalLayers.ClearanceField

/-! A single partition encodes every off-diagonal endpoint choice, for
all nonnegative radii at once. The exterior partitions are read directly
from the clearance function. No grid or completeness is required. -/
open Lean.Grind Std RN Unified
namespace CriticalLayers
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
variable {d : Nat}
open Unified.Filtration
variable {S T U : VecD K d → Prop} {W : CutsD K d} {p q x y : VecD K d}
variable {a b r s t u v e : K} {c : VecD K d → K}
open Station
namespace FiltrationCode
variable {n : Nat} {pins : Fin n → VecD K d} {i j : Fin n}

abbrev Radius (K : Type) [LE K] [Field K] := {r : K // 0 ≤ r}

/-- Isolated labels are kept even when the pin has ceased to be safe. -/
def classes (pins : Fin n → VecD K d) (S : VecD K d → Prop) : Partition n where
  rel i j := i = j ∨ ArcD S (pins i) (pins j)
  laws := by
    refine ⟨fun _ => .inl rfl,?_,?_⟩
    · rintro i j (rfl | arc)
      · exact .inl rfl
      exact .inr arc.rev
    rintro i j k (rfl | a) b
    · exact b
    rcases b with rfl|b
    · exact .inr a
    exact .inr (a.join b)

theorem classes_mono (pins : Fin n → VecD K d) (sub : ∀ x, S x → T x) :
    Refines (classes pins S) (classes pins T) := by
  intro i j m
  exact Or.imp_right (fun p => p.mono sub) m

def above (pins : Fin n → VecD K d) (c : VecD K d → K) (r : Radius K) :=
  classes pins (fun x => r.val < c x)
def level (pins : Fin n → VecD K d) (S : VecD K d → Prop) (r : Radius K) :=
  classes pins (SafeMargin S r.val)
def atLeast (pins : Fin n → VecD K d) (c : VecD K d → K) (r : Radius K) :=
  classes pins (fun x => r.val ≤ c x)

theorem nested (pins : Fin n → VecD K d) (f : FieldOf S c) :
    Nested (above pins c) (level pins S) (atLeast pins c) := by
  refine ⟨fun r => classes_mono pins (fun _ h => f.closed_of_lt r.property h),
    fun r => classes_mono pins (fun _ h => f.closed_bound r.property h),?_⟩
  intro r s
  by_cases le : r.val ≤ s.val
  · refine .inl (classes_mono pins ?_)
    intro x m y near
    exact m y (fun i => by have := near i; grind)
  exact .inr (classes_mono pins (fun _ h => by grind))

noncomputable def message (pins : Fin n → VecD K d) (c : VecD K d → K)
    (S : VecD K d → Prop) := pack (above pins c) (level pins S)

def readPair (pins : Fin n → VecD K d) (c : VecD K d → K) (msg : Partition n)
    (r : Radius K) := unpack (above pins c) (atLeast pins c) msg r

theorem off_diagonal (f : FieldOf S c) (ne : i ≠ j) (r : Radius K) :
    readPair pins c (message pins c S) r i j ↔
      ArcD (SafeMargin S r.val) (pins i) (pins j) := by
  unfold readPair message
  rw [(nested pins f).decode r i j]
  exact or_iff_right ne

theorem diagonal (p : VecD K d) : ArcD S p p ↔ S p := by
  refine ⟨?_,fun h => (PolyD.point h).arc⟩
  rintro ⟨γ,e,_,m,_⟩
  rw [← e]
  exact m 0 (by grind) (by grind)

def membership (pins : Fin n → VecD K d) (S : VecD K d → Prop)
    (r : Radius K) (i : Fin n) := SafeMargin S r.val (pins i)

def readMatrix (pins : Fin n → VecD K d) (c : VecD K d → K)
    (m : Radius K → Fin n → Prop) (msg : Partition n) (r : Radius K) (i j : Fin n) :=
  if i = j then m r i else readPair pins c msg r i j

theorem all_radii (f : FieldOf S c) (pins : Fin n → VecD K d) :
    ∃ msg : Partition n, ∀ t : K, ∀ nt : 0 ≤ t, ∀ i j,
      readMatrix pins c (membership pins S) msg ⟨t,nt⟩ i j ↔
      ArcD (SafeMargin S t) (pins i) (pins j) := by
  refine ⟨message pins c S,?_⟩
  intro t nt i j
  unfold readMatrix
  split
  · next e => subst j; exact (diagonal _).symm
  · next ne => exact off_diagonal f ne ⟨t,nt⟩

/-- One additional status bit per pin suffices when self-reachability
is not supplied to the decoder, including when clearance is zero. -/
def flags (pins : Fin n → VecD K d) (c : VecD K d → K) (S : VecD K d → Prop)
    (i : Fin n) := SafeMargin S (c (pins i)) (pins i)

def readFlags (pins : Fin n → VecD K d) (c : VecD K d → K)
    (bits : Fin n → Prop) (t : Radius K) (i : Fin n) :=
  t.val < c (pins i) ∨ (t.val = c (pins i) ∧ bits i)

theorem diagonal_flags (f : FieldOf S c) (pins : Fin n → VecD K d) :
    readFlags pins c (flags pins c S) = membership pins S := by
  funext t i
  apply propext
  constructor
  · rintro (lt|⟨e,h⟩)
    · exact f.closed_of_lt t.property lt
    unfold membership
    rw [e]
    exact h
  intro h
  have k := f.closed_bound t.property h
  by_cases e : t.val = c (pins i)
  · exact .inr ⟨e,by unfold flags; rw [← e]; exact h⟩
  exact .inl (by grind)

end FiltrationCode
end CriticalLayers
