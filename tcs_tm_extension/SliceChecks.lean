import ReviewProofs
import SliceCache

namespace SliceChecks
open Wiring.Phase.Guards Wiring.Phase.Guards.Front
open Unified.Rails.Endpoint

def boxInput (p : Nat) : Bits.Stream :=
  let b := (2:Int)^(p-1)
  let a := 4*b + b/2
  let c := 6*b + b/2
  let x : Point := (0,8,32)
  let y : Point := (1,15,60)
  fieldCode.put ((p,0,12),((x,y),(x,y)),[(a,a,c,c)])

def readBoth (s : Bits.Stream) := (cachedBits false s,cachedBits true s)
def check (s : Bits.Stream) : Option (Nat × Nat × Output × Output) := do
  let I ← readBits3 s
  let a ← cachedBits false s
  let b ← cachedBits true s
  return (H I,(plan I).cost,a,b)

def basic (lo hi a b : Point) (rows : List Record4) :=
  fieldCode.put ((3,0,3),((lo,hi),(a,b)),rows)

def origin : Point := (0,0,0)
def center : Point := (1/8,1/8,1/8)
def facing : Point := (1/8,0,0)
def left : Point := (-1/16,-1/16,-1/16)
def right : Point := (1/16,5/16,5/16)

def regress : List (String × Bits.Stream) :=
  [("invalid",[]),
   ("outside",basic origin origin facing origin []),
   ("no-rows", basic left right origin origin []),
   ("duplicate", basic left right origin origin [(0,0,0,0),(0,0,0,0)]),
   ("point", basic origin origin origin origin [(0,0,0,0)]),
   ("clipped-wall",basic (-1/16,1/8,-1/16) right (0,1/8,0) (0,1/8,0) [(0,0,0,0)]),
   ("upper-wall",basic left (1/16,3/8,5/16) (0,3/8,0) (0,3/8,0) [(2,2,0,0)]),
   ("corner-owned",basic left right origin (0,1/4,1/4) [(0,0,0,0),(1,1,1,1)]),
   ("corner-split",basic left right (0,0,1/4) (0,1/4,0) [(0,0,1,1),(1,1,0,0)]),
   ("uncovered",basic left (5/16,1/16,1/16) facing origin [(0,0,0,0)]),
   ("cooperation",basic left (5/16,1/16,1/16) facing origin [(0,0,0,0),(1,1,1,1)]),
   ("octants",basic origin (1/4,1/4,1/4) center center [(0,1,0,1),(1,2,1,2)]),
   ("one-missing",basic origin (1/4,1/4,1/4) center center
      [(0,1,0,1),(1,2,1,1),(1,1,1,2)]),
   ("sealed",basic left (1,1/16,1/16) origin (1,0,0) [(1,1,1,1),(3,3,3,3)])]

#eval regress.map fun (name,s) => (name,check s)
def actual := regress.map fun (_,s) => readBoth s
def expected : List (Option Output × Option Output) :=
  [(none,none),(none,none)] ++
  [((0,false),(0,false)),((1,true),(1,true)),((1,true),(0,false)),
   ((1,true),(0,false)),((1,true),(0,false)),((1,true),(2,false)),((2,false),(2,false)),
   ((1,true),(1,false)),((1,true),(1,true)),((1,true),(1,true)),((1,true),(1,false)),
   ((2,false),(2,false))].map (fun (a,b) => (some a,some b))
#guard actual == expected
#guard check (boxInput 5) == some (16,32,(1,false),(1,false))

def bridge (p : Nat) : Bits.Stream :=
  let b := (2:Int)^(p-1)
  let a := 4*b + b/2
  let c := 6*b + b/2
  let x : Point := (0,8,32)
  let y : Point := (1,15,60)
  let i : Point := (1/4,47/4,191/4)
  let j : Point := (3/4,45/4,189/4)
  fieldCode.put ((p,0,12),((x,y),(i,j)),[(a,a,c,c)])

#eval check (bridge 5)
#eval check (boxInput 32)
#eval check (bridge 32)

#print axioms Wiring.Phase.Guards.Front.phase_compression
end SliceChecks
