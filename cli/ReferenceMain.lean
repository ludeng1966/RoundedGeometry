import RN32Proof.Prepared

def main (args : List String) : IO UInt32 := do
  let (solve, files) := match args with
    | "--rational" :: xs => (RN.preparedRationalD,xs)
    | xs => (RN.preparedBinaryD,xs)
  if files.isEmpty then
    IO.eprintln "usage: rn32_reference [--rational] scene [scene ...]"
    return 2
  for file in files do
    let stmt ← IO.FS.readFile file
    match solve stmt with
    | .error e =>
      IO.eprintln ("REJECT " ++ e)
      return 1
    | .ok none => IO.println "EMPTY"
    | .ok (some (r,attained)) => IO.println s!"{r} {if attained then "closed" else "open"}"
  return 0
