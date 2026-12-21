import ReviewProofs
namespace PhaseChecks
open Unified.Rails.Endpoint Wiring.Phase.Guards Wiring.Phase.Guards.Front
open Wiring.Phase.Guards.Front.Cost

def signedPairs := (List.range 31).all fun i => (List.range 31).all fun j =>
  let x := (i:Int)-15
  let y := (j:Int)-15
  (Serial.before 4 x y).1 == decide (x < y) &&
    (Serial.add 4 x y).1 == x+y && (Serial.multiply 4 x y).1 == x*y &&
    (Serial.evenFlag x) == decide (x%2=0)

def quotients := (List.range 31).all fun i => (List.range 15).all fun j =>
  let x := (i:Int)-15
  let y := j+1
  (Serial.floorBy 4 x y).1 == x/(y:Int) &&
    (Serial.rational 4 x y).1 == some (Rat.divInt x y) &&
    (Serial.euclid 4 9 x.natAbs y).1 == x.natAbs.gcd y

def origin : Point := (0,0,0)
def sample := fieldCode.put ((3,0,3),((origin,(1/4,1/4,1/4)),
  ((1/8,1/8,1/8),(1/8,1/8,1/8))),[(0,1,0,1),(1,2,1,2)])
def overflow := fieldCode.put ((3,0,3),((origin,origin),(origin,origin)),[(0,64,0,0)])
def swapped := fieldCode.put ((3,0,3),((origin,origin),(origin,origin)),[(1,0,0,0)])

def sameParse (s : Bits.Stream) :=
  let q := SerialRead.decode s
  let x := q.1.map (fun I => (I.body.words.length,pointData I.source,pointData I.target))
  let y := (readBits3 s).map (fun I => (I.body.words.length,pointData I.source,pointData I.target))
  x == y && decide (q.2 ≤ SerialRead.decodeMax s.length)

def shorter := (List.range (sample.length+1)).all fun i => sameParse (sample.take i)

def reductions := (List.range 7).all fun k =>
  (Serial.raiseSmall 44 70 k).1 == 70^k

def smoke (σ : Bool) : Option (Output × Nat × Nat) := do
  let I ← (SerialRead.decode sample).1
  let w := 14
  let c := fun t => (columnCells w 8 I t).1
  let p := pack I c
  let z := loadAll w I σ p c
  let P := makePlan w p.data z.1.limit
  let g := calcCore w p I σ z.1 P.1
  return (g.1,P.1.cost,g.2+P.2+z.2)

#eval (signedPairs,quotients,shorter,reductions)
#eval smoke false
#eval smoke true
#eval report sample true
#guard (runBits false []).1 == none
#guard (runBits true [true,false,true]).1 == none
#guard cachedBits true overflow == none
#guard cachedBits false swapped == none
#guard ((report sample true).map Prod.fst) == some (1,true)
#guard (runBits true []).2 ≤ startMax 0
end PhaseChecks
