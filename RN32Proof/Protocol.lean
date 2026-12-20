import RN32Proof.Bridge
import RN32Proof.Fast.FastMonoid
import RN32Proof.Fast.GridCut
namespace RN

structure Entry where
  mask : Nat
  l : Int
  h : Int
  part : Summary
  deriving Inhabited

def slotWord (width idx : Nat) := if idx < width then idx else idx-width
def slotHeight (width : Nat) (lo hi : Int) (idx : Nat) := if idx < width then lo else hi

def leafBoxes (stmt : Stmt) (rail : Bool) (lo hi : Int) (mask : Nat) : Array (Array Seg) :=
  let width := stmt.words.size
  (Array.range (2*width)).map fun idx =>
    let word := slotWord width idx
    if mask.testBit word then Array.ofFn (gridCell stmt rail (slotHeight width lo hi idx) word)
    else #[]

def leafBox (dim : Nat) (boxes : Array (Array Seg)) (idx : Nat) : Box dim :=
  fun axis => boxes[idx]![axis.val]!

def liveSlots (width mask : Nat) (boxes : Array (Array Seg)) :=
  (List.range (2*width)).filter fun idx =>
    mask.testBit (slotWord width idx) && boxes[idx]!.all (fun seg => seg.a ≤ seg.b)

def leafPins (stmt : Stmt) (active : Array Bool) (height : Int) (box : Box (Dim stmt)) :=
  (List.range (min 2 (min stmt.pins.size stmt.pts.size))).filter fun idx =>
    active[idx]! && stmt.pins[idx]![0]! == height && containsPt box stmt.pins[idx]!

def maskedEdges (stmt : Stmt) (rail : Bool) (active : Array Bool) (lo hi : Int) (mask : Nat) :=
  let width := stmt.words.size
  let boxes := leafBoxes stmt rail lo hi mask
  let box := leafBox (Dim stmt) boxes
  let live := liveSlots width mask boxes
  (live.flatMap fun idx =>
    let prev := live.filter fun other => other < idx && decide (contactP rail (box other) (box idx))
    let pins := leafPins stmt active (slotHeight width lo hi idx) (box idx)
    [(idx,idx)] ++ prev.map (fun other => (other,idx)) ++ pins.map (fun pin => (idx,2*width+pin))).toArray

def amalg (width : Nat) (lhs rhs : Summary) : Summary :=
  let size := 2*width+2
  fastSummarize size (Array.range size)
    (portLinks size lhs id ++ portLinks size rhs id).toArray (lhs.closed+rhs.closed)

abbrev CutGrid := Array (Array (Seg × Seg))

def cutGrid (stmt : Stmt) (rail : Bool) (lo hi : Int) (mask : Nat) : CutGrid :=
  (Array.range stmt.words.size).map fun word =>
    if mask.testBit word then
      (Array.range stmt.axes.size).map fun axis =>
        if axis == 0 then (default,default) else
          (gridCut stmt rail axis word lo,gridCut stmt rail axis word hi)
    else #[]

def sharedRod (ends : Seg × Seg) : Bool :=
  ends.1.a ≤ ends.1.b && ends.1.a == ends.2.a && ends.1.b == ends.2.b

def apartCuts (lhs rhs : Seg × Seg) : Bool :=
  lhs.2.a > lhs.1.b || rhs.2.a > rhs.1.b || lhs.1.b+2 ≤ rhs.2.a || rhs.1.b+2 ≤ lhs.2.a

def rodPass (stmt : Stmt) (rail : Bool) (lo hi : Int) (lhs rhs : Nat) : Bool :=
  let table := cutGrid stmt rail lo hi (lhs ||| rhs)
  let words := List.range stmt.words.size
  let axes := (List.range stmt.axes.size).drop 1
  let exclusive := words.filter fun word => rhs.testBit word && !lhs.testBit word
  words.all fun word =>
    if lhs.testBit word then
      if rhs.testBit word then axes.all fun axis => sharedRod table[word]![axis]!
      else exclusive.all fun other =>
        axes.any fun axis => apartCuts table[word]![axis]! table[other]![axis]!
    else true

def directedGapD (x z y t : Seg) : Bool :=
  z.a > x.b || t.a > y.b || x.a-z.a == y.b-t.b || x.a ≤ t.b || z.a ≥ y.b+2

end RN
