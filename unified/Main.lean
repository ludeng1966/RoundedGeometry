import RN32Proof
open RN

def fail (code : UInt32) (msg : String) : IO UInt32 := do
  (← IO.getStderr).write (msg.toUTF8.push 10); return code

def checkFiles (stmt dag : String) (extra : Option (String × String)) : IO UInt32 := try
  let some source := String.fromUTF8? (← IO.FS.readBinFile stmt) | return (← fail 1 "reject")
  let some proof := String.fromUTF8? (← IO.FS.readBinFile dag) | return (← fail 1 "reject")
  let mut request := none
  if let some (mode,file) := extra then
    unless mode == "0" || mode == "1" do return (← fail 1 "reject")
    let some text := String.fromUTF8? (← IO.FS.readBinFile file) | return (← fail 1 "reject")
    request := some (mode == "1",text)
  match verifyCLI source proof request with
  | .error _ => fail 1 "reject"
  | .ok out => (← IO.getStdout).write out.render.toUTF8; return 0
catch _ => fail 1 "reject"
def main : List String → IO UInt32
  | [stmt,dag] => checkFiles stmt dag none
  | [stmt,dag,mode,file] => checkFiles stmt dag (some (mode,file))
  | _ => fail 2 "usage"
