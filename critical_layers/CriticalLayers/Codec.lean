import CriticalLayers

/-! Small executable client of the public library. All rationals
are exact. Input parsing and display are outside the proof library. -/
open RN Unified CriticalLayers.Station CriticalLayers.FiltrationCode
open CriticalLayers.FiltrationCode.Solver

namespace Demo
variable {n : Nat}

def testProgram : Program 2 :=
  ⟨fun _ => binary32,fun i => if i=0 then -67108899 else 50331656,
    fun i => if i=0 then -67108893 else 50331664,[[mkGate 1 high]]⟩

def points (i : Fin 5) : VecD Rat 2 := fun k => if k=0 then -67108896 else
  50331648 + (([10,11,13,14,16] : List Rat)[i.val]?).getD 0

def saved (f : Table n) : Vector (Vector Answer n) n :=
  Vector.ofFn fun i => Vector.ofFn (f i)

def frozen (x : Vector (Vector Answer n) n) : Table n := fun i j => x[i.val][j.val]

def showAnswer : Answer → String
  | none => "."
  | some (r,b) => toString r ++ (if b then "+" else "-")

def natural (s : String) : IO Nat := do
  match s.trimAscii.toString.toNat? with
  | some v => pure v
  | none => throw (IO.userError s!"Expected a nonnegative integer in {s}")

def rational (s : String) : IO Rat := do
  match s.splitOn "/" with
  | [a] => return (← natural a : Nat)
  | [a,b] =>
    let d ← natural b
    if d=0 then throw (IO.userError "Denominator must be positive")
    let u ← natural a
    return (u:Rat) / (d:Rat)
  | _ => throw (IO.userError s!"Invalid rational {s}")

def parse (s : String) : IO Answer := do
  let x := s.trimAscii.toString
  if x="." then return none
  let b := x.endsWith "+"
  unless b || x.endsWith "-" do throw (IO.userError s!"Expected a trailing + or - in {x}")
  let r ← rational (x.dropEnd 1).toString
  if r=0 && !b then throw (IO.userError "Use . for an empty spectrum and 0+ for a singleton")
  return some (r,b)

def load {X : Type} [Inhabited X] (file : String) (cell : String → IO X) :
    IO ((n : Nat) × (Fin n → Fin n → X)) := do
  let lines := ((← IO.FS.readFile file).splitOn "\n").filter fun l => !l.trimAscii.isEmpty
  if lines.isEmpty then throw (IO.userError "Empty table")
  let a ← lines.mapM fun l => do
    let xs ← (l.splitOn ",").mapM cell
    return xs.toArray
  let grid := a.toArray
  if grid.all (fun xs => xs.size == grid.size) then
    return ⟨grid.size,fun i j => (grid[i.val]?.getD #[])[j.val]?.getD default⟩
  throw (IO.userError "The matrix must be square")

def below := CriticalLayers.Profile.testOrder

def validate (T : Table n) (off : Bool := false) : IO Unit := do
  if !off && CriticalLayers.Profile.check T then return
  for i in List.finRange n do
    for j in List.finRange n do
      if T i j != T j i then throw (IO.userError s!"Not symmetric at {i.val},{j.val}")
      for k in List.finRange n do
        if (!off || (i != j && j != k && i != k)) &&
            !(below (T i j) (T i k) || below (T j k) (T i k)) then
          throw (IO.userError s!"Inconsistent path spectra for {i.val},{j.val},{k.val}")
  unless off do throw (IO.userError "Invalid endpoint or inconsistent report")

def matrix (T : Table n) (off : Bool := false) : IO Unit := do
  for i in List.finRange n do
    IO.println (String.intercalate "," ((List.finRange n).map fun j =>
      if off && i == j then "_" else showAnswer (T i j)))

def binary (v k : Nat) :=
  if k=0 then "ε" else String.ofList (((List.range k).reverse).map
    (fun i => if v.testBit i then '1' else '0'))

def cost (n : Nat) : IO Unit :=
  IO.println s!"n={n}  Bell={Numbering.ways n 0}  off_bits={offWidth n}  full_bits={fullWidth n}"

open CriticalLayers
def adaptiveMatrix (H : Heights n) (full : Bool) (v : Nat) : Table n :=
  let words := Profile.expand H full v
  frozen (saved (Profile.reportAt H (Profile.extractBit H words)))

def adaptive (T : Table n) : IO Unit := do
  let H := heights T
  for full in [false,true] do
    let cnt := Profile.messages H full
    let v := Profile.sendLocal T full
    let name := if full then "local_full" else "local_off"
    IO.println s!"{name}={v}  messages={cnt}  bits={binary v (width cnt)}"
    if v ≥ cnt then throw (IO.userError "Adaptive code exceeds its range")
    let U := adaptiveMatrix H full v
    for i in List.finRange n do
      for j in List.finRange n do
        if (full || i != j) && U i j != T i j then
          throw (IO.userError s!"Adaptive round trip failed at {i.val},{j.val}")

def inspect (file : String) : IO Unit := do
  let ⟨n,H⟩ ← load file rational
  unless Profile.checkHeight H do throw (IO.userError "Invalid height matrix")
  cost n
  IO.println "radius  parent  children  optional  off_count  full_count"
  for z in Profile.events H do
    let a := Profile.children H z
    let b := Profile.optional H true z
    IO.println s!"{z.1}  {z.2.val}  {repr a}  {repr b}  {Profile.childCount H false z}  {Profile.childCount H true z}"
  let s := Profile.messages H false
  let t := Profile.messages H true
  IO.println s!"off_messages={s}  full_messages={t}  off_bits={width s}  full_bits={width t}"

def run (T : Table n) : IO Unit := do
  validate T
  cost n
  IO.println "reports"
  matrix T
  let H := heights T
  IO.println "heights"
  for i in List.finRange n do
    IO.println (String.intercalate "," ((List.finRange n).map fun j => toString (H i j)))
  let m := encode T
  let a := Numbering.index m.labels
  let v := Numbering.serial m
  IO.println s!"labels={repr (List.ofFn m.labels)}"
  IO.println s!"off={a}  bits={binary a (offWidth n)}"
  IO.println s!"full={v}  bits={binary v (fullWidth n)}"
  let full := Numbering.packet n v
  let sub := packetOff n a
  let U := decode H full
  let V := decode H sub
  for i in List.finRange n do
    for j in List.finRange n do
      if U i j != T i j || (i != j && V i j != T i j) then
        throw (IO.userError s!"Round trip failed at {i.val},{j.val}")
  adaptive T
  IO.println "PASS round trip"

def unpack (file code : String) (off : Bool) (fixed : Bool := false) : IO Unit := do
  let ⟨n,H⟩ ← load file rational
  -- A numerical peak is also bounded by both diagonal clearances.
  unless Profile.checkHeight H do throw (IO.userError "Invalid height matrix")
  let v ← natural code
  if fixed then
    let limit := Profile.messages H (!off)
    if v ≥ limit then throw (IO.userError s!"Code out of range, expected an integer below {limit}")
    let U := adaptiveMatrix H (!off) v
    unless Profile.check U && Profile.sendLocal U (!off) == v do
      throw (IO.userError "Decoded table failed verification")
    return ← matrix U off
  let limit := Numbering.ways n 0 * (if off then 1 else 2^n)
  if v ≥ limit then throw (IO.userError s!"Code out of range, expected an integer below {limit}")
  let payload := if off then packetOff n v else Numbering.packet n v
  let T := frozen (saved (decode H payload))
  validate T off
  if v != (if off then sendOff T else send T) then
    throw (IO.userError "This code is not canonical for these heights")
  matrix T off

end Demo

def main (args : List String) : IO Unit := do
  match args with
  | [] | ["demo"] => Demo.run (Demo.frozen (Demo.saved (answers Demo.testProgram Demo.points)))
  | ["cost",s] => Demo.cost (← Demo.natural s)
  | ["encode",file] =>
    let ⟨_,T⟩ ← Demo.load file Demo.parse
    Demo.run T
  | ["inspect",file] => Demo.inspect file
  | ["local",file,valueText] => Demo.unpack file valueText false true
  | ["local-off",file,valueText] => Demo.unpack file valueText true true
  | ["decode",file,valueText] => Demo.unpack file valueText false
  | ["off",file,valueText] => Demo.unpack file valueText true
  | _ => throw (IO.userError
      "Codec.lean demo | cost N | encode reports.csv | decode heights.csv INTEGER | off heights.csv INTEGER | inspect heights.csv | local heights.csv INTEGER | local-off heights.csv INTEGER")
