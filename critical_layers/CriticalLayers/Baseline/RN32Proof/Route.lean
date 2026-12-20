import RN32Proof.DyadicFastTube
namespace RN.Route
abbrev V (s : Stmt) := VecD Rat (Dim s)
abbrev T (s : Stmt) := TileD Rat (Dim s)
abbrev Leg (s : Stmt) := TransitD Rat (Dim s)
def realBit (i : Int) : Rat := dyadicD i
def clip (s : Stmt) (b : Box (Dim s)) : T s :=
  let lo := Array.ofFn fun i => realBit (max s.axes[i.val]!.lo (wall ((b i).a-1)))
  let hi := Array.ofFn fun i => realBit (min s.axes[i.val]!.hi (wall (b i).b))
  ⟨fun i => lo[i.val]!,fun i => hi[i.val]!⟩
def center {s} (t : T s) : V s := fun i => (t.lo i+t.hi i)/2
def margin {s} (t : T s) (v : V s) (r : Rat) : Rat := Id.run do
  let mut u := r
  for i in List.finRange (Dim s) do u := min u (min (v i-t.lo i) (t.hi i-v i))
  return u
def extendLeg {s} (xs : Array (Leg s)) (src : SourceD (Dim s)) (t : T s) (a b : V s) :=
  Id.run do
    let mut vs := xs
    let mut x := a
    for i in List.finRange (Dim s) do
      if x i != b i then
        let arr := Array.ofFn (fun j => if i == j then b j else x j)
        x := fun j => arr[j.val]!
        vs := vs.push ⟨src,t,x⟩
    if vs.size == xs.size then vs := vs.push ⟨src,t,b⟩
    return vs

def wireRadius (v : Rat) : Rat :=
  let n := v.num.natAbs
  let unit := 2^(n.log2 - 63)
  let b := n / unit
  let r := 2*(n%unit)
  let m := if r > unit || (r == unit && b%2 == 1) then b+1 else b
  if v ≤ 0 then 0 else (↑(m*unit) : Rat) / ↑v.den

def WalkOK (s : Stmt) (mode : Bool) (radius : Rat) :=
  Query (fullGraph s mode) ∧ (if mode then AcceptedTubeD s radius else radius = 0)

def walk (s : Stmt) (o : Bool) (records : List Record) :
    Except String {radius : Rat // WalkOK s o radius} := do
  if mode : o = true then
    let result ← Fast.verify s records wireRadius
    return ⟨result.val,by subst o; simpa [WalkOK] using result.property⟩
  else
    let y := s.axes[0]!
    let mut prev : Option (Trail s o) := none
    for record in records do
      unless record.word < s.words.size && max record.first record.last ≤ (y.full.b-y.full.a).toNat do throw "range"
      for idx in [:record.distance + 1] do
        let j := y.full.a + Int.ofNat (record.offset idx)
        prev := some (← visit s o prev (code s.words.size j record.word))
    let some trail := prev | throw "empty"
    if stop : marked s o trail.last 1 then
      return ⟨0,trail_queryD trail stop,by rw [ite_eq_right mode]⟩
    else throw "end"

def RouteOK (s : Stmt) (mode : Bool) (text : String) (radius : Rat) :=
  canonicalEndD text ∧
  ((∃ word : Nat, fields text = ["segment",toString word] ∧ mode = false ∧ radius = 0 ∧ SegmentOKD s word) ∨
    ((fields text).head? ≠ some "segment" ∧ ∃ records : List Record,
      records ≠ [] ∧ records.flatMap Record.tokens = fields text ∧ WalkOK s mode radius))

def route (s : Stmt) (mode : Bool) (text : String) :
    Except String {radius : Rat // RouteOK s mode text radius} := do
  if ending : canonicalEndD text then
    let tokens := fields text
    -- Valid numeric fields are bounded by the layer span or the word count.
    -- Reject unbounded decimal work before toNat?; command tags fit in 7 bytes.
    let y := s.axes[0]!.full
    let digits := (toString (max (y.b-y.a).toNat s.words.size)).utf8ByteSize
    unless tokens.all (fun t => t.utf8ByteSize ≤ max 7 digits) do throw "field length"
    if cmd : tokens.head? = some "segment" then
      match eq : tokens with
      | ["segment",arg] =>
        let word ← number arg
        if test : mode = false ∧ SegmentOKD s word.val then
          return ⟨0,ending,.inl ⟨word.val,by rw [word.property]; exact eq,test.1,rfl,test.2⟩⟩
        else throw "segment"
      | _ => throw "segment arity"
    else
      let records ← collect tokens [] tokens rfl
      if nonempty : records.val ≠ [] then
        let result ← walk s mode records.val
        return ⟨result.val,ending,.inr ⟨cmd,_,nonempty,records.property,result.property⟩⟩
      else throw "empty"
  else throw "trailing padding"

def exact (v : Rat) : String := Id.run do
  if v == 0 then return "0x0p0"
  let n := v.num.natAbs
  let e : Int := (n.log2 : Int) - v.den.log2 - 63
  let b := (n <<< 63) >>> n.log2
  let mut a := "0x"
  for i in [:16] do
    a := a.push ("0123456789abcdef".toList[((b >>> (4*(15-i)))%16)]!)
  return a ++ "p" ++ toString e
end RN.Route
