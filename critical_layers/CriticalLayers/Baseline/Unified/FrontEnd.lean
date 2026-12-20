import Unified.WordValidity

/-! Refine both command-line solvers from strings, including the
malformed-input branches. No rank validity assumption is left to callers. -/
open Lean.Grind Std
namespace Unified
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
open RN Wiring
namespace Legacy
variable {s : Stmt} {D : DenQ} {c : Scene s}

abbrev Output := Except String (Option (Rat × Bool))

def binary (file : String) : Output := do
  let s ← parseAll statement file
  if s.pts.size = 2 then
    if h : 0 < Dim s then return solve unitDenD (binarySceneD s) h
    else throw "dimension"
  else throw "two pins required"

def exact (file : String) : Output :=
  match parseQ file "0" with
  | none => .error "statement"
  | some a =>
    if h : readyD a = true then .ok (solve a.den a.scene ((ready_iffD a).mp h).1)
    else .error "box or dimension"

theorem binary_eq (complete : CompleteD K) (file : String) :
    binary file = solveBinaryD file := by
  unfold binary solveBinaryD
  cases h : parseAll statement file with
  | error => rfl
  | ok s =>
    have g := statement_goodD (parse_successD _ _ _ h)
    change (if s.pts.size = 2 then
        if hd : 0 < Dim s then Except.ok (solve unitDenD (binarySceneD s) hd)
        else Except.error "dimension"
      else Except.error "two pins required") = (if s.pts.size = 2 then
        Except.ok (cachedSceneD unitDenD (binarySceneD s))
      else Except.error "two pins required")
    have pos : 0 < Dim s := g.dim
    rw [dite_eq_left pos,agree complete _ (binary_finiteD g) g.valid]

theorem exact_eq (complete : CompleteD K) (file : String) :
    exact file = solveRationalD file := by
  unfold exact solveRationalD
  cases h : parseQ file "0" with
  | none => rfl
  | some a =>
    by_cases ok : readyD a = true
    · have v := (ready_iffD a).mp ok
      simp only [ok,↓reduceDIte,↓reduceIte,agree complete v.1 v.2 (parsed_valid h)]
    simp [ok]

theorem from_binary (complete : CompleteD K) (file : String) {o : Option (Rat × Bool)}
    (h : binary file = .ok o) :
    ∃ s, parseAll statement file = .ok s ∧ s.pts.size = 2 ∧
      AnswerSpecD (PhysicalD s (dyadicD (K:=K))) (liftMargin (pinMargin s 0))
        (liftMargin (pinMargin s 1)) o := by
  rw [binary_eq complete] at h
  exact parsed_solverD complete file o h

theorem from_exact (complete : CompleteD K) (file : String) {o : Option (Rat × Bool)}
    (h : exact file = .ok o) :
    ∃ a, parseQ file "0" = some a ∧ 0 < Dim a.stmt ∧ SceneFiniteD a.den a.scene ∧
      AnswerSpecD (RegionQ (K:=K) a.den a.scene)
        (lift a.den a.scene.p) (lift a.den a.scene.b) o := by
  rw [exact_eq complete] at h
  exact parsed_rationalD complete file o h

end Legacy
end Unified
