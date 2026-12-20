import CriticalLayers

/-! Dump every local rank in two reading modes. The Python test obtains
the answer sets without using events, their factors or their ranking. -/
open CriticalLayers Profile FiltrationCode.Solver
variable {n : Nat}

def serialize (H : Heights n) : String :=
  let ids := List.finRange n
  String.intercalate "," (ids.flatMap fun i => ids.map (fun j => toString (H i j)))

def sample (name : String) (f : Heights n) : IO Unit := do
  let m := Vector.ofFn fun i => Vector.ofFn (f i)
  let H : Heights n := fun i j => m[i.val][j.val]
  let ok := checkHeight H
  let head := [name,toString n,serialize H,toString ok]
  unless ok do
    IO.println (String.intercalate "\t" head)
    return
  let ids := List.finRange n
  let mut row := head
  for full in [false,true] do
    let count := messages H full
    let mut codes := #[]
    for t in List.range count do
      let w := expand H full t
      let a := Vector.ofFn fun i => Vector.ofFn (extractBit H w i)
      let B : Bits n := fun i j => a[i.val][j.val]
      let T := reportAt H B
      unless check T && sendLocal T full == t do
        throw (IO.userError s!"rank {name} {full} {t}")
      let mut bits := 0
      for i in ids do
        for j in ids do
          if heights T i j != H i j || hit (T i j) != B i j then
            throw (IO.userError s!"height {name} {full} {t} {i} {j}")
          if B i j then bits := bits + 2^(n*i.val+j.val)
      codes := codes.push (toString bits)
    row := row ++ [toString count,String.intercalate "," codes.toList]
  IO.println (String.intercalate "\t" row)

def symmetric (n : Nat) (u : Nat) : Heights n := fun i j =>
  let h := max i.val j.val
  let l := min i.val j.val
  ((u / 3^(h*(h+1)/2+l) % 3 : Nat) : Rat)

def main : IO Unit := do
  for n in [0,1,2,3] do
    for u in List.range (3^(n*(n+1)/2)) do sample s!"sym-{n}-{u}" (symmetric n u)
  sample "roof" (fun i j : Fin 2 => if i=j then 3 else 5/2)
  sample "nested" (fun i j : Fin 3 => if i=j then 3 else if max i.val j.val = 2 then 1 else 2)
  sample "ties" (fun _ _ : Fin 4 => 0)
  sample "separate" (fun i j : Fin 4 => if i=j then 3 else if i.val/2 = j.val/2 then 2 else 1/3)
  sample "demo" (fun i j : Fin 5 =>
    let a := min i.val j.val
    let b := max i.val j.val
    if a = 0 || b = 4 then 0 else if a = 1 then 1 else if b = 3 then 2 else 3)
  sample "asymmetric" (fun i _ : Fin 2 => if i.val = 0 then 2 else 1)
  sample "negative" (fun _ _ : Fin 1 => -1)
  sample "above-self" (fun i j : Fin 2 => if i = j then 1 else 2)
  sample "inconsistent" (fun i j : Fin 3 => if i = j then 3 else if i.val+j.val = 2 then 1 else 2)
