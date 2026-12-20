import CriticalLayers

/-! Executable tests of the integer codec on simultaneous two-event
tables. The matrices here use the formula proved in Roof.solve.
The physical programs themselves are exercised separately. -/
open CriticalLayers.FiltrationCode
open CriticalLayers.FiltrationCode.Solver

def codeRows (n : Nat) : IO Unit := do
  let ids := List.finRange n
  let H : Heights n := fun i j => if i=j then 3 else 5/2
  for t in List.range (Numbering.ways n 0) do
    let raw := Numbering.digits n 0 t
    let written := packetOff n t
    let a := written.labels
    if Numbering.index a != t then throw (IO.userError s!"rank mismatch {n} {t}")
    let word := String.intercalate "," (ids.map (fun i => toString raw[i.val]))
    let names := String.intercalate "," (ids.map (fun i => toString (a i).val))
    for flag in List.range (2^n) do
      let T : Table n := fun i j =>
        some (H i j,if i=j then flag.testBit i.val else raw[i.val] == raw[j.val])
      let packet := encode T
      let full := Numbering.serial packet
      unless full == t * 2^n + flag do throw (IO.userError s!"encode {n} {t} {flag}")
      let back := Numbering.packet n full
      for i in ids do
        for j in ids do
          if decode H back i j != T i j || (flag == 0 && i != j && decode H written i j != T i j) then
            throw (IO.userError s!"decode {n} {t} {flag} {i} {j}")
    IO.println s!"{n}	{t}	{word}	{names}	{offWidth n}	{fullWidth n}	{2^n}"

def main : IO Unit := do
  for n in [1,2,3,4,5,6] do codeRows n
