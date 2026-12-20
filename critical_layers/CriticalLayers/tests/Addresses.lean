import CriticalLayers

/-! Addresses are read from the executable fixed-height codec. Sample
the actual reflections on a point in each orthant. -/
open RN CriticalLayers Profile Profile.Orthant FiltrationCode.Numbering FiltrationCode.Solver

def inspectSlots {n : Nat} (name : String) (H : Heights n) : IO Unit := do
  let limit := messages H true
  let k := width limit
  let ids := List.finRange n
  let locations := List.range (2^k)
  for t in locations do
    let u := digitsOf k t
    let a := Vector.ofFn fun i => Vector.ofFn (Orthant.table H u i)
    let B : Bits n := fun i j => a[i.val][j.val]
    let T := reportAt H B
    unless check T do throw (IO.userError s!"bad copy {name} {t}")
    let label := flagsNumber (serials H k B)
    let mut mask := 0
    for i in ids do
      for j in ids do
        if B i j then mask := mask + 2^(n*i.val+j.val)
    let mut row := #[]
    for v in locations do
      let z := digitsOf k v
      let base : VecD Rat 1 := fun _ => 23
      let x := Orthant.join (flip z (axis k (4:Rat))) base
      let y := reflect u x
      if point y 0 != 23 then throw (IO.userError "base has moved")
      row := row.push (toString (flagsNumber (address (tag y))))
    IO.println (String.intercalate "\t" [name,toString k,toString limit,toString t,toString label,
       toString mask,String.intercalate "," row.toList])

def main : IO Unit := do
  inspectSlots "sym-0-0" (fun _ _ : Fin 0 => 0)
  inspectSlots "sym-1-0" (fun _ _ : Fin 1 => 0)
  inspectSlots "sym-2-0" (fun _ _ : Fin 2 => 0)
  inspectSlots "roof" (fun i j : Fin 2 => if i=j then 3 else 5/2)
  inspectSlots "nested" (fun i j : Fin 3 => if i=j then 3 else if max i.val j.val = 2 then 1 else 2)
  inspectSlots "ties" (fun _ _ : Fin 4 => 0)
