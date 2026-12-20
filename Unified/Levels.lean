import Unified.Enumeration
import Unified.Persistence

/-! One grid interface for erosion of the given set, erosion of its
interior, and the left limit at a positive radius. At zero we explicitly
define the last convention to return the original set. -/
open Lean.Grind Std
namespace Unified
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
open RN Wiring
variable {d : Nat}

open Margin
namespace Quotients
variable {S : VecD K d → Prop} {V : CutsD Rat d} {f : VecD Rat d → Bool}
variable {a b : VecD Rat d} {u : Rat} {n : Nat}
open Filtration

inductive Mode
| closed
| interior
| limit
deriving DecidableEq, Repr

namespace Mode
variable {W : CutsD K d} {e : K}

open Classical in
noncomputable def track : Mode → (VecD K d → Prop) → K → VecD K d → Prop
  | .closed, S, e => SafeMargin S e
  | .interior, S, e => SafeMargin (InteriorD S) e
  | .limit, S, e => if e = 0 then S else SafeOpenD S e

def byFlag (σ : Bool) := if σ then interior else closed

omit [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] in
theorem from_flag (σ : Bool) :
    (byFlag σ).track S = Erode S σ := by cases σ <;> rfl

theorem regular (g : OnGrid W S) (m : Mode) : Family W (m.track S) := by
  cases m
  · exact closed_family g
  · exact closed_family g.interior
  have h := limit_family g
  have eq (a : K) (p : 0 < a) : Mode.limit.track S a = SafeOpenD S a := by
    simp [track,show a ≠ 0 by grind]
  refine ⟨fun a p => by rw [eq a p]; exact h.grid a p,?_,?_⟩
  · intro a b p le
    rw [eq a p,eq b (by grind)]
    exact h.down p le
  intro a b pa pb align
  rw [eq a pa,eq b pb]
  exact h.move pa pb align

theorem grid (g : OnGrid W S) (m : Mode) (ne : 0 ≤ e) :
    OnGrid (shiftedD W e) (m.track S e) := by
  by_cases z : e = 0
  · subst e
    cases m
    · exact g.closed_grid (by grind)
    · exact g.strict_grid (by grind)
    have h := g.closed_grid (s:=0) (by grind)
    rw [safe_zeroD] at h
    simpa [track] using h
  exact (regular g m).grid _ (by grind)

def source (m : Mode) (S : VecD K d → Prop) := if m = interior then InteriorD S else S

def full (m : Mode) (u : Rat) := decide (m ≠ limit ∨ u = 0)

theorem body (m : Mode) (u : Rat) (S : VecD K d → Prop) :
    m.track S (ratLineD u) =
      if m.full u then SafeMargin (m.source S) (ratLineD u)
      else SafeOpenD (m.source S) (ratLineD u) := by
  cases m
  · simp [track,full,source]
  · simp [track,full,source]
  by_cases z : u = 0
  · simp [track,full,source,z,rationalLineD.zero,safe_zeroD]
  have k : ratLineD (K:=K) u ≠ 0 := by
    intro h
    apply z
    have v := (rationalLineD (K:=K)).order u 0
    have w := (rationalLineD (K:=K)).order 0 u
    rw [h,rationalLineD.zero] at v w
    grind
  simp [track,full,source,z,k]

end Mode

/-- A face belongs to the interior precisely when it is not incident
to any of the cells outside the original set. -/
def safeFace (V : CutsD Rat d) (bad : List (VecD Rat d)) (x : VecD Rat d) :=
  bad.all fun y => !faceTestD V x y

theorem safe_face (V : CutsD Rat d) (f : VecD Rat d → Bool) :
    safeFace V (unsafeTableD V f) = interiorTestD V f := by
  funext x
  apply Bool.eq_iff_iff.mpr
  simp only [safeFace,unsafeTableD,interiorTestD,List.all_eq_true,List.mem_filter,
    Bool.or_eq_true,Bool.not_eq_true']
  grind

def failures (V : CutsD Rat d) (f : VecD Rat d → Bool) (m : Mode) :=
  let bad := unsafeTableD V f
  if m = .interior then unsafeTableD V (safeFace V bad) else bad

def testAt (V : CutsD Rat d) (m : Mode) (bad : List (VecD Rat d)) (u : Rat)
    (x : VecD Rat d) := tableTestD (m.full u) V bad x u

theorem at_spec (g : OnGrid (embedCutsD V) S) (h : RealizesD f S) (m : Mode) (u : Rat) :
    RealizesD (testAt V m (failures V f m) u) (m.track S (ratLineD u)) := by
  let k := if m = .interior then interiorTestD V f else f
  have v : RealizesD k (m.source S) := by
    unfold k Mode.source
    split
    · exact interior_testD g h
    exact h
  have c : OnGrid (embedCutsD V) (m.source S) := by
    unfold Mode.source
    split
    · exact g.interior
    exact g
  have b : failures V f m = unsafeTableD V k := by
    simp only [failures,safe_face,k]
    split <;> rfl
  intro x
  rw [testAt,b,table_correctD c v,Mode.body]
  cases m.full u <;> rfl

def atLevel (V : CutsD Rat d) (m : Mode) (bad : List (VecD Rat d)) (u : Rat) :=
  withMemo (shiftedD V u) fun W => roots W (testAt V m bad u)

def representatives (V : CutsD Rat d) (f : VecD Rat d → Bool) (m : Mode) (u : Rat) :=
  withMemo V fun W => atLevel W m (failures W f m) u

theorem representatives_spec (complete : CompleteD K) (g : OnGrid (embedCutsD V) S)
    (h : RealizesD f S) (m : Mode) (ne : 0 ≤ u) :
    Reps (m.track S (ratLineD u)) (SameComponentD (m.track S (ratLineD u)))
      ((representatives V f m u).map embedPointD) := by
  have z := Mode.grid g m ((rat_nonnegD u).mpr ne)
  rw [← shift_liftD] at z
  simp only [representatives,atLevel,withMemo_eq]
  exact roots_reps complete z (at_spec g h m u)

theorem count_spec (complete : CompleteD K) (g : OnGrid (embedCutsD V) S)
    (h : RealizesD f S) (m : Mode) (ne : 0 ≤ u) :
    Components (m.track S (ratLineD u)) n ↔ (representatives V f m u).length = n := by
  have k : Components (m.track S (ratLineD u)) (representatives V f m u).length :=
    ⟨_,representatives_spec complete g h m ne,List.length_map _⟩
  exact ⟨fun v => components_unique k v,fun v => v ▸ k⟩

end Quotients
end Unified
