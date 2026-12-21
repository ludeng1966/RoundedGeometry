import SceneCheck

/- Check the comparison on all two-pin reports in Table C1.
   This does not calculate heights or read physical geometry. -/
namespace SceneReplay
open CriticalLayers CriticalLayers.FiltrationCode CriticalLayers.FiltrationCode.Solver

def H : Heights 2 := fun i j => if i = j then 3 else 5/2

def bits (code : Nat) (i j : Fin 2) : Bool :=
  if i = j then code.testBit i.val else code.testBit 2

def proposal (code : Nat) : Table 2 := fun i j => some (H i j, bits code i j)

def row (i : Nat) : String :=
  String.ofList ((List.range 8).map fun j =>
    if SceneCheck.accept (proposal j) H (bits i) then '1' else '0')

def perform : IO Unit := do
  for i in List.range 8 do
    let T := proposal i
    if !Profile.check T then throw (IO.userError "unexpected consistency failure")
    let cert := SceneCheck.buildTreeCert T
    if !SceneCheck.checkTree T cert then throw (IO.userError "O(n) tree certificate check failed")
    let decoded := Solver.read H (send T)
    for j in List.finRange 2 do
      for k in List.finRange 2 do
        if decoded j k != T j k then throw (IO.userError "round-trip mismatch")
    IO.println s!"C2 {i} {row i} {send T}"
  let absent : Table 1 := fun _ _ => none
  let singleton : Table 1 := fun _ _ => some (0,true)
  let duplicate : Table 1 := fun _ _ => some (0,false)
  let zero : Heights 1 := fun _ _ => 0
  let miss := fun (_ _ : Fin 1) => false
  let ok := fun (_ _ : Fin 1) => true
  unless SceneCheck.accept absent zero miss && SceneCheck.accept singleton zero ok &&
      !SceneCheck.accept singleton zero miss && !SceneCheck.accept absent zero ok &&
      !SceneCheck.accept duplicate zero miss && !SceneCheck.accept absent (fun _ _ => 1) miss do
    throw (IO.userError "zero or height control failed")
  IO.println "C2 controls PASS"

#eval perform
end SceneReplay
