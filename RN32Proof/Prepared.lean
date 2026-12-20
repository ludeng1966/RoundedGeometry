import Unified.Memo
import RN32Proof.ParsedSolver

/-! Cache the coordinate vectors and translated cuts in the specialized
solver, using the same refinement as the mixed-format solver. -/
namespace RN
open Unified

def preparedSceneD {s : Stmt} (D : DenQ) (g : Scene s) :=
  prepared (sceneCutsD D g) (sceneTestD D g) (pinsRatD D g.p) (pinsRatD D g.b)

theorem prepared_sceneD {s : Stmt} (D : DenQ) (g : Scene s) :
    preparedSceneD D g = cachedSceneD D g := prepared_eq ..

def preparedBinaryD (file : String) : Except String (Option (Rat × Bool)) := do
  let s ← parseAll statement file
  if s.pts.size = 2 then return preparedSceneD unitDenD (binarySceneD s)
  else throw "two pins required"

def preparedRationalD (file : String) : Except String (Option (Rat × Bool)) :=
  match parseQ file "0" with
  | none => .error "statement"
  | some a => if readyD a then .ok (preparedSceneD a.den a.scene) else .error "box or dimension"

theorem prepared_binaryD (file : String) : preparedBinaryD file = solveBinaryD file := by
  simp only [preparedBinaryD,solveBinaryD,prepared_sceneD]

theorem prepared_rationalD (file : String) : preparedRationalD file = solveRationalD file := by
  unfold preparedRationalD solveRationalD
  cases parseQ file "0" <;> simp [prepared_sceneD]

end RN
