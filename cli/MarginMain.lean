import RN32Proof.ErodedQuotient
import RN32Proof.RationalMargin
def main (args : List String) : IO UInt32 := do
  let [file,e,arg] := args | return 2
  try
    let stmt ← IO.FS.readFile file
    let cert ← if arg.startsWith "@" then do
      let data ← IO.FS.readFile (arg.drop 1).toString
      pure data.trimAscii.toString
    else pure arg
    match RN.verifyAllMargins stmt e cert with
    | .ok () => IO.println "ACCEPT"; return 0
    | .error msg => IO.println ("REJECT " ++ msg); return 1
  catch _ =>
    IO.println "REJECT file"
    return 1
