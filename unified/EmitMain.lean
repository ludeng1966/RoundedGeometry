import FastWords
import RankReduction
import Evaluation
open Wiring Wiring.Frame

/- Test adapter for normalized benchmark rows. A line contains the prefix
(outermost first), followed by signed literals in groups of three.
The parser and the printer are outside the mathematical theorems. -/
def parseFormula (line : String) : Option Formula := do
  let q::xs := line.splitOn " " | none
  let Q := q.toList.toArray
  guard (Q.all fun c => c == 'E' || c == 'A')
  let rows := (← xs.mapM String.toInt?).toArray
  let n := Q.size
  let m := rows.size/3
  guard (rows.size == 3*m)
  guard (rows.all fun x => 1 ≤ x.natAbs && x.natAbs ≤ n)
  let uni := fun j => Q[n-1-j]? == some 'A'
  let atLit := fun c i => rows[3*c+i]?.getD 1
  if a : 0 < n then
    if h : 2 ≤ m then
      if b : m%2 = 0 then
        if g : uni (n-1) = false then
          return ⟨n,m,a,h,b,uni,g,fun c i => ((atLit c i).natAbs-1)%n,
            fun c i => decide (0 < atLit c i),fun _ _ _ _ => Nat.mod_lt _ a⟩
        else none
      else none
    else none
  else none

def showWord (w : Word) :=
  s!"{w.horiz.lo} {w.horiz.hi} {w.vert.lo} {w.vert.hi}"

def showSite (f : Formula) (p : Site) :=
  s!"{p.k} {p.x} {zInput f p.z}"

def output (f : Formula) : IO Unit := do
  let ⟨a,b,c⟩ := batch f
  IO.println s!"{prec f} {scaleN} {farL f} {xHi f} {zInput f (-ticks f/16)} {zInput f (ticks f/16)} {showSite f (start f)} {showSite f (stop f)} {a.length} {b.length} {c.length} {if evaluate f then 1 else 0}"
  let rows := (a ++ b ++ c).map fun w => showWord w ++ "\n"
  IO.print (String.join rows)
where
  scaleN := Pillar.scale f.n

def main (args : List String) : IO UInt32 := do
  let [path] := args | return 2
  for row in (← IO.FS.lines path) do
    match parseFormula row.trimAscii.toString with
    | some f => output f
    | none => return 1
  return 0
