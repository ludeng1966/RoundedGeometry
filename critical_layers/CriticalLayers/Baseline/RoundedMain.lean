import Unified.FrontEnd

/-! Command-line adapter. The two statement solvers are proved in
Unified.FrontEnd. The rank batch printer is an independent test driver. -/
open Unified

private def readRankLine (line : String) : Option (Rank.Format × Rat) := do
  let [p,l,h,n,d] := RN.splitQ line | none
  let p ← p.toNat?
  let l ← l.toInt?
  let h ← h.toInt?
  let n ← n.toInt?
  let d ← d.toNat?
  guard (d > 0)
  if k : 2 ≤ p then
    if s : l ≤ h then
      return (⟨p,l,h,k,s⟩,Rat.divInt n d)
    else none
  else none

private def runRanks (file : String) : IO UInt32 := do
  for line in (← IO.FS.lines file) do
    let some (f,x) := readRankLine line | do
      IO.eprintln "REJECT rank input"
      return 1
    match Unified.exactRound f x with
    | none => IO.println "OVERFLOW"
    | some i => IO.println s!"{i} {value f i}"
  return 0

def main (args : List String) : IO UInt32 := do
  if let ["--round",file] := args then
    return ← runRanks file
  let (solve, files) := match args with
    | "--rational" :: xs => (Legacy.exact,xs)
    | xs => (Legacy.binary,xs)
  if files.isEmpty then
    IO.eprintln "usage: rounded_reference [--rational] scene [scene ...] | --round inputs"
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
