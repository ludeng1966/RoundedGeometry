import RowsSize
open Wiring.Rows

/- Plain-text regression driver. Tests send a padded triple per clause
or a positive pair per monotone row. Validation and printing
are outside the proof boundary. -/
def render (f : Spec) (k off decoded : Nat) : IO Unit := do
  let ws := words f
  let showPoint (t : Bool) := s!"{(probe f t).x} {zInput f (probe f t).z}"
  IO.println s!"{f.prec} {N f} {farL f} {xHi f} {zInput f (-ticks f/16)} {zInput f (ticks f/16)} {showPoint false} {showPoint true} {ws.length} {formulaCount f} {k} {off} {decoded}"
  for w in ws do
    IO.println s!"{w.horiz.lo} {w.horiz.hi} {w.vert.lo} {w.vert.hi}"

def rowCase (s : String) : Option (IO Unit) := do
  let mode::rs::bs::tail := s.splitOn " " | none
  let r ← rs.toNat?
  let b ← bs.toNat?
  let xs ← tail.mapM String.toInt?
  guard (xs.all (fun x => 0 < x.natAbs && x.natAbs ≤ r))
  if hr : 0 < r then
    if mode = "M" then
      let m := xs.length/2
      guard (xs.length = 2*m && b == 0 && xs.all (fun x => x>0))
      if hm : 0 < m then
        let bit := fun i => ((xs[i]?.getD 1).natAbs - 1)%r
        let A : Mono := ⟨r,m,fun i => bit (2*i),fun i => bit (2*i+1),hr,hm,
          fun _ _ => ⟨Nat.mod_lt _ hr,Nat.mod_lt _ hr⟩⟩
        return render A.rows A.K A.offset (formulaCount A.rows - A.offset)
      else none
    else
      guard (mode == "S" || (mode == "D" && b == 2))
      let m := xs.length/3
      guard (xs.length = 3*m)
      if hm : 0 < m then
        if eb : b ≤ 2 then
          let lit := fun c i => xs[3*c+i]?.getD 1
          let A : CNF := ⟨r,m,fun c i => ⟨((lit c i).natAbs-1)%r,decide (lit c i>0)⟩,
            hr,hm,fun _ _ _ _ => Nat.mod_lt _ hr⟩
          if mode = "D" then
            return render A.query A.dummy.K A.dummy.offset (A.recover (formulaCount A.query))
          return render (A.chain b eb) A.K A.offset A.K
        else none
      else none
  else none

def main (args : List String) : IO UInt32 := do
  let [file] := args | return 2
  for s in (← IO.FS.lines file) do
    let some run := rowCase s.trimAscii.toString | return 1
    run
  return 0
