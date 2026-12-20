import RN32Proof.RigidFiber
def main (args : List String) : IO UInt32 := do
  let [file] := args | return 2
  try
    let s ← IO.FS.readFile file
    if RigidFiber.runLine s.trimAscii.toString then
      IO.println "ACCEPT"
      return 0
    return 1
  catch _ => return 1
