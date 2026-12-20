import Unified.Canonical
import Reduction

/-! Turn the generated word lists into the common program without a
discretization assumption. No correctness hypothesis on the rows is
needed for this semantic transformation. -/
open Lean.Grind Std
namespace Unified
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
open RN Wiring Wiring.Frame Margin
namespace Rails
variable {f : Formula} {t : Nat} {e : K}

def gate (f : Formula) (t : Nat) (i : Fin 3) (u : Interval) : Unified.Gate 3 :=
  ⟨0,i,shifted f t,rank f u.lo,rank f u.hi⟩

def tests (f : Formula) (t : Nat) (w : Word) :=
  [gate f t 1 w.horiz,gate f t 2 w.vert]

def program (f : Formula) (t : Nat) (ws : List Word) : Program 3 :=
  let F := shifted f t
  ⟨fun _ => F,fun i => value F (first f i),fun i => value F (last f i),ws.map (tests f t)⟩

def probe (f : Formula) (t : Nat) (p : Site) : VecD Rat 3 :=
  fun i => value (shifted f t) (coords f p i)

theorem lift_probe (f : Formula) (t : Nat) (p : Site) :
    embedPointD (K:=K) (probe f t p) = ShiftedProbe f K t p := by
  funext i
  rw [embedPointD,probe,lift_value,unit_shift]
  rfl

theorem rows (f : Formula) (t : Nat) (ws : List Word) (v : VecD Int 3) :
    (∃ w ∈ ws.map (tests f t), ∀ g ∈ w, g.Pass
      (Unified.Gate.centres K (fun _ => shifted f t) v)) ↔
    let F := shifted f t
    let c := RealAxis.centre (delta K f t) F
    let ok := fun (i : Fin 3) (I : Interval) =>
      ∃ j, Rounds (delta K f t) F (c (v 0)+c (v i)) j ∧
        c (rank f I.lo) ≤ c j ∧ c j ≤ c (rank f I.hi)
    ∃ w ∈ ws, ok 1 w.horiz ∧ ok 2 w.vert := by
  have pair (w : Word) (P : Unified.Gate 3 → Prop) :
      (∀ g ∈ tests f t w, P g) ↔ P (gate f t 1 w.horiz) ∧ P (gate f t 2 w.vert) := by
    simp [tests]
  have evt (P : List (Unified.Gate 3) → Prop) :
      (∃ w ∈ ws.map (tests f t), P w) ↔ ∃ w ∈ ws, P (tests f t w) := by
    simp only [List.mem_map]
    constructor
    · rintro ⟨_,⟨w,g,rfl⟩,h⟩; exact ⟨w,g,h⟩
    rintro ⟨w,g,h⟩; exact ⟨_,⟨w,g,rfl⟩,h⟩
  rw [evt]
  simp only [pair,Unified.Gate.Pass,gate,Unified.Gate.centres,unit_shift,
    center_le (delta_pos K f t)]

theorem semantics (f : Formula) (t : Nat) (ws : List Word) :
    (program f t ws).Region (K:=K) = ShiftedPhysical f K t ws := by
  funext x
  simp only [Program.Region,program,rows,lift_value,unit_shift,ShiftedPhysical]

def solve (f : Formula) (t : Nat) :=
  (program f t (words f false 0)).diagram.solve (probe f t (start f)) (probe f t (stop f))

theorem answer (complete : CompleteD K) (f : Formula) (t : Nat) :
    AnswerSpecD (ShiftedPhysical f K t (words f false 0))
      (ShiftedProbe f K t (start f)) (ShiftedProbe f K t (stop f)) (solve f t) := by
  have h := (program f t (words f false 0)).correct complete (by decide)
    (probe f t (start f)) (probe f t (stop f))
  rwa [semantics,lift_probe,lift_probe] at h

theorem truth (complete : CompleteD K) (low : 0 ≤ e) (room : 2*e < delta K f t) :
    reportsD (solve f t) e ↔ Truth f := by
  rw [← (answer complete f t).spectrum,shift_physical,shift_probe,shift_probe,
    and_iff_right low]
  exact physical_truth complete (delta_pos K f t) low room f false

theorem nonempty (complete : CompleteD K) (f : Formula) (t : Nat) :
    (solve f t).isSome = true ↔ Truth f := by
  rw [(answer complete f t).nonempty,shift_physical,shift_probe,shift_probe]
  have h := physical_truth complete (delta_pos K f t) (e:=0) (by grind)
    (by have := delta_pos K f t; grind) f false
  rwa [zero_original] at h

end Rails
end Unified
