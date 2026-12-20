import RN32Proof.OrthotopeTopology
import RN32Proof.PortMonoid
namespace RN
abbrev Parse := StateT (List String) (Except String)
def requireP (b : Bool) (msg : String) : Parse Unit := do
  unless b do throw msg
def token : Parse String := do
  let x::xs ← get | throw "eof"
  set xs
  return x
def num : Parse Int := do
  let u ← token
  let some n := u.toInt? | throw "decimal"
  requireP (toString n == u) "canonical decimal"
  return n
def expect (x : Int) (msg : String) : Parse Unit := do requireP ((← num) == x) msg
def hexDigits : List Char → Nat → Option Nat
  | [],n => some n
  | c::cs,n =>
    let x := c.toNat
    if (48 ≤ x ∧ x ≤ 57) ∨ (97 ≤ x ∧ x ≤ 102) then
      hexDigits cs (16*n + if x ≤ 57 then x-48 else x-87)
    else none

def hexBits (len : Nat) : Parse Nat := do
  let s ← token
  requireP (s.length == len) "width"
  let u := hexDigits s.toList 0
  requireP u.isSome "hex"
  return u.getD 0
def f32 : Parse Int := do
  let u ← hexBits 8
  let i : Int := (u % 2147483648 : Nat)
  requireP (i ≤ top) "finite32"
  return if u ≥ 2147483648 then -i else i

def scale : Int := 2^924
def key (x : Int) := round x scale

def rankGuess (value : Int) : Int :=
  let magnitude := value.natAbs
  let exponent := max 1 (magnitude.log2 - (924+23))
  let shift := 924 + exponent
  let whole := magnitude >>> shift
  let fraction := magnitude % (1 <<< shift)
  let half := 1 <<< (shift-1)
  let up := fraction > half || (fraction == half && whole.testBit 0)
  let rank := Int.ofNat ((exponent-1)*8388608 + whole + up.toNat)
  if value < 0 then -rank else rank

def checkedKey (value : Int) :=
  let rank := rankGuess value
  if -top < rank ∧ rank < top ∧ ¬leftOf value scale (rank-1) ∧ leftOf value scale rank
  then rank else round value scale

@[csimp] public theorem checkedKey_eq : key = checkedKey := by
  funext value
  unfold key checkedKey
  dsimp only
  split
  · rename_i valid
    obtain ⟨lowerBound, upperBound, low, high⟩ := valid
    have spec := (round_spec value scale (Int.pow_pos (by decide))).2
    simp only [leftOf, decide_eq_true_eq] at low high
    have upper := (spec _ (by omega) upperBound).mpr high
    have lower := mt (spec (rankGuess value-1) (by omega) (by omega)).mp low
    omega
  · rfl

def wall (i : Int) := wall2 i * (scale/2)
def f64 : Parse Int := do
  let u ← hexBits 16
  let e := (u >>> 52) % 2048
  let m : Nat := u % (2^52)
  let x : Int := Int.ofNat (if e == 0 then m else (2^52+m) <<< (e-1))
  requireP (x < wall top) "overflow"
  return if u ≥ 2^63 then -x else x

structure Axis where
  lo : Int
  hi : Int
  full : Seg
  core : Seg
  deriving Inhabited
def axis : Parse Axis := do
  let l ← f64
  let h ← f64
  requireP (l ≤ h) "axis"
  let a := key l
  let b := key h
  let core := if l == h then (⟨1,0⟩ : Seg) else
    ⟨a + (if a < b && l == wall a then 1 else 0), b - (if a < b && h == wall (b-1) then 1 else 0)⟩
  return ⟨l,h,⟨a,b⟩,core⟩
def Axis.span (t : Axis) (inner : Bool) := if inner then t.core else t.full
def Axis.star (t : Axis) (x : Int) : Array Int := Id.run do
  let i := key x
  let mut s := #[i]
  if i > t.full.a && wall (i-1) == x then s := s.push (i-1)
  if i < t.full.b && wall i == x then s := s.push (i+1)
  return s

abbrev CutTable := Array (Thunk (Array (Thunk (Array (Thunk Seg)))))

-- First index whose rounded sum exceeds k. The virtual neighbours
-- ±(top+1) give the two overflow walls without saturating the sum.
def boundary (r : Seg) (y k : Int) :=
  let v := wall2 k - 2*q y
  lower (fun i => 2*q i > v || (2*q i == v && k%2 != 0)) r.a (r.b+1)

def rawCut (axes : Array Axis) (words : Array (Array Seg)) (inner : Bool)
    (layer : Int) (word dim : Nat) : Seg :=
  let span := axes[dim]!.span inner
  let target := words[word]![dim-1]!
  ⟨boundary span layer (target.a-1),boundary span layer target.b - 1⟩

def cutTable (axes : Array Axis) (words : Array (Array Seg)) (inner : Bool) : CutTable :=
  let span := (axes[0]?.getD default).span inner
  let limit := min (2048 / max 1 words.size) (span.b-span.a+1).toNat
  Array.ofFn fun idx : Fin limit => Thunk.mk fun _ =>
    Array.ofFn fun word : Fin words.size => Thunk.mk fun _ =>
      Array.ofFn fun dim : Fin axes.size => Thunk.mk fun _ =>
        rawCut axes words inner (span.a+idx.val) word.val dim.val

class CutCache (axes : Array Axis) (words : Array (Array Seg)) where
  outer : CutTable
  inner : CutTable
  correctOuter : outer = cutTable axes words false
  correctInner : inner = cutTable axes words true

instance instCutCache (axes : Array Axis) (words : Array (Array Seg)) : CutCache axes words where
  outer := cutTable axes words false
  inner := cutTable axes words true
  correctOuter := rfl
  correctInner := rfl

structure Stmt where
  axes : Array Axis
  words : Array (Array Seg)
  pts : Array (Array Int)
  pins : Array (Array Int)
  [cache : CutCache axes words]
  deriving Inhabited

def interval : Parse Seg := do
  let a ← f32
  let b ← f32
  requireP (a ≤ b) "word"
  return ⟨a,b⟩
def statement : Parse Stmt := do
  requireP ((← token) == "U" ++ "11E") "magic"
  let d ← num
  requireP (2 ≤ d && d ≤ 32) "dimension"
  let m ← num
  let n ← num
  requireP (m > 0 && m ≤ 64 && (n == 0 || n == 2)) "arity"
  let mut t := #[]
  for _ in [:d.toNat] do t := t.push (← axis)
  let mut ws := #[]
  for _ in [:m.toNat] do
    let mut row := #[]
    for _ in [1:d.toNat] do row := row.push (← interval)
    ws := ws.push row
  let mut pts := #[]
  for _ in [:n.toNat] do
    let mut p := #[]
    for a in t do
      let x ← f64
      requireP (a.lo ≤ x && x ≤ a.hi) "point"
      p := p.push x
    pts := pts.push p
  return ⟨t,ws,pts,pts.map (·.map key)⟩

def cut (s : Stmt) (o : Bool) (d w : Nat) (j : Int) : Seg :=
  let r := s.axes[d]!.span o
  let t := s.words[w]![d-1]!
  ⟨boundary r j (t.a-1),boundary r j t.b - 1⟩

def cachedCut (s : Stmt) (o : Bool) (d w : Nat) (j : Int) :=
  let start := ((s.axes[0]?.getD default).span o).a
  let table := if o then s.cache.inner else s.cache.outer
  if start ≤ j then
    match table[(j-start).toNat]?.bind (fun row => row.get[w]?.bind fun box => box.get[d]?) with
    | some item => item.get
    | none => rawCut s.axes s.words o j w d
  else rawCut s.axes s.words o j w d

@[csimp] public theorem cut_cached_eq : @cut = @cachedCut := by
  funext stmt mode dim word layer
  unfold cachedCut
  rw [stmt.cache.correctOuter, stmt.cache.correctInner]
  rw [show (if mode then cutTable stmt.axes stmt.words true else cutTable stmt.axes stmt.words false)
        = cutTable stmt.axes stmt.words mode by cases mode <;> rfl]
  change rawCut stmt.axes stmt.words mode layer word dim = _
  let span := (stmt.axes[0]?.getD default).span mode
  by_cases low : span.a ≤ layer
  · have eq : span.a + ((layer-span.a).toNat : Int) = layer := by omega
    by_cases inside : (layer-span.a).toNat < min (2048 / max 1 stmt.words.size) (span.b-span.a+1).toNat
    · by_cases hw : word < stmt.words.size <;> by_cases hd : dim < stmt.axes.size <;>
        simp only [cutTable, ← show span = (stmt.axes[0]?.getD default).span mode from rfl, low, inside, hw, hd, Array.getElem?_ofFn,
          dite_true, dite_false, ite_true, Option.bind, Thunk.get, eq]
    · simp only [cutTable, ← show span = (stmt.axes[0]?.getD default).span mode from rfl, low, inside, Array.getElem?_ofFn,
        dite_false, ite_true, Option.bind]
  · exact ite_eq_right low |>.symm
abbrev Dim (s : Stmt) := s.axes.size
def cell (s : Stmt) (o : Bool) (j : Int) (w : Nat) : Box (Dim s) :=
  fun i => if i.val = 0 then ⟨j,j⟩ else cut s o i.val w j
variable {D : Nat}
def containsPt (x : Box D) (p : Array Int) : Bool :=
  decide (∀ i, (x i).has p[i.val]!)
def liveND (x : Box D) := ∀ i, (x i).live
def contactP (o : Bool) (x y : Box D) :=
  if o then (∀ i, near (x i) (y i)) ∧
    ∀ i j, ¬ overlap (x i) (y i) → ¬ overlap (x j) (y j) → i = j
  else (∀ i, owns (x i) (y i)) ∨ (∀ i, owns (y i) (x i))
def uniqueGap (x y : Box D) :=
  match (List.finRange D).filter (fun idx => !overlap (x idx) (y idx)) with
  | [] => true
  | first :: rest => rest.all (· == first)

public theorem uniqueGap_eq (x y : Box D) :
    uniqueGap x y ↔ ∀ left right, ¬ overlap (x left) (y left) →
      ¬ overlap (x right) (y right) → left = right := by
  let gaps := (List.finRange D).filter fun idx => !overlap (x idx) (y idx)
  have mem (idx : Fin D) : ¬ overlap (x idx) (y idx) ↔ idx ∈ gaps := by simp [gaps]
  simp only [mem, uniqueGap]
  unfold gaps
  generalize (List.finRange D).filter (fun idx => !overlap (x idx) (y idx)) = items
  cases items <;> simp [List.all_eq_true]
  rename_i first rest
  constructor
  · intro same left right lhs rhs
    exact (lhs.elim id (same left)).trans (rhs.elim id (same right)).symm
  · exact fun same idx member => same idx first (.inr member) (.inl rfl)

instance contactDec (o : Bool) (x y : Box D) : Decidable (contactP o x y) := by
  unfold contactP
  split
  · exact decidable_of_iff ((∀ idx, near (x idx) (y idx)) ∧ uniqueGap x y)
      (and_congr_right fun _ => uniqueGap_eq x y)
  · infer_instance
def touch (o : Bool) (x y : Box D) :=
  let a := Array.ofFn x
  let b := Array.ofFn y
  decide (contactP o (fun i : Fin D => a[i.val]'(by simp [a])) (fun i => b[i.val]'(by simp [b])))
theorem touch_spec (o : Bool) (x y : Box D) : touch o x y ↔ contactP o x y := by
  simp [touch]
def covers_hypercube (axes : List (Nat × Array Int)) (boxes : List (Array Seg)) : Bool :=
  match axes with
  | [] => !boxes.isEmpty
  | (i,a)::rest => !boxes.isEmpty && a.all fun z =>
    covers_hypercube rest (boxes.filter fun b => b[i]!.has z)
def spansStar (b : Array Seg) (xs : List (Nat × Array Int)) :=
  xs.all fun t => t.2.all fun z => b[t.1]!.has z

theorem one_star (xs : List (Nat × Array Int)) (bs : List (Array Seg))
    (b : Array Seg) (m : b ∈ bs) (h : spansStar b xs) : covers_hypercube xs bs := by
  induction xs generalizing bs with
  | nil => cases bs <;> simp_all [covers_hypercube]
  | cons x xs ih =>
    obtain ⟨i,a⟩ := x
    simp only [spansStar,List.all_cons,Bool.and_eq_true] at h
    rw [covers_hypercube,Bool.and_eq_true]
    refine ⟨by cases bs <;> simp_all,Array.all_eq_true_iff_forall_mem.mpr ?_⟩
    intro z hz
    exact ih _ (List.mem_filter.mpr ⟨m,Array.all_eq_true_iff_forall_mem.mp h.1 z hz⟩) h.2

abbrev StarAxis := Nat × Array Int
abbrev StarBoxes := List (Array Seg)

def pivotScore (boxes : StarBoxes) (axis : StarAxis) :=
  boxes.countP fun box => !axis.2.all (fun rank => box[axis.1]!.has rank)

def bestAxis (boxes : StarBoxes) (head : StarAxis) : List StarAxis → StarAxis
  | [] => head
  | next :: tail =>
    let best := bestAxis boxes next tail
    if pivotScore boxes best > pivotScore boxes head then best else head

theorem bestAxis_spec (boxes : StarBoxes) (head : StarAxis) (tail : List StarAxis) :
    bestAxis boxes head tail ∈ head :: tail ∧ ∀ axis ∈ head :: tail,
      pivotScore boxes axis ≤ pivotScore boxes (bestAxis boxes head tail) := by
  induction tail generalizing head with
  | nil => simp [bestAxis]
  | cons next tail ih =>
    have := ih next
    rw [bestAxis]; dsimp only; split <;> grind

def successors (boxes : StarBoxes) (axis : StarAxis) :=
  (axis.2.toList.map fun rank => boxes.filter fun box => box[axis.1]!.has rank).eraseDups

def pivotSteps : Nat → List StarAxis → StarBoxes → Bool
  | 0, _, boxes => !boxes.isEmpty
  | _+1, [], boxes => !boxes.isEmpty
  | fuel+1, head::tail, boxes =>
    !boxes.isEmpty && (boxes.any (fun box => spansStar box (head::tail)) ||
      let best := bestAxis boxes head tail
      let rest := (head::tail).erase best
      (successors boxes best).all (pivotSteps fuel rest))

def starPrefix (axes : List StarAxis) := axes.takeWhile fun axis => !axis.2.toList.isEmpty

def covers_pivot (axes : List StarAxis) (boxes : StarBoxes) :=
  let live := starPrefix axes
  pivotSteps live.length live boxes

def decodeMask : StarBoxes → Nat → StarBoxes
  | [], _ => []
  | box :: tail, mask =>
    let rest := decodeMask tail (mask / 2)
    if mask.testBit 0 then box :: rest else rest

def boxBits (keep : Array Seg → Bool) : StarBoxes → Nat
  | [] => 0
  | box :: tail => 2 * boxBits keep tail + (keep box).toNat

def allowMask (boxes : StarBoxes) (axis : StarAxis) (rank : Int) :=
  boxBits (fun box => box[axis.1]!.has rank) boxes

structure MaskAxis where
  full : Nat
  choices : List Nat

def compileAxis (boxes : StarBoxes) (axis : StarAxis) : MaskAxis :=
  let choices := axis.2.toList.map (allowMask boxes axis)
  ⟨choices.foldr (· &&& ·) (2^boxes.length-1), choices⟩

def popcount (mask : Nat) : Nat :=
  if mask = 0 then 0 else popcount (mask / 2) + (mask.testBit 0).toNat
termination_by mask

def maskScore (mask : Nat) (axis : MaskAxis) :=
  popcount (mask &&& (mask - (mask &&& axis.full)))

def pickMask (mask : Nat) (head : MaskAxis) : List MaskAxis → MaskAxis × List MaskAxis
  | [] => (head, [])
  | next :: tail =>
    let best := pickMask mask next tail
    if maskScore mask best.1 > maskScore mask head then (best.1, head :: best.2)
    else (head, next :: tail)

def remainingFull (axes : List MaskAxis) (mask : Nat) :=
  axes.foldr (fun axis bits => axis.full &&& bits) mask

def maskSteps : Nat → List MaskAxis → Nat → Bool
  | 0, _, mask => mask != 0
  | _+1, [], mask => mask != 0
  | fuel+1, head::tail, mask =>
    mask != 0 && (remainingFull (head::tail) mask != 0 ||
      let best := pickMask mask head tail
      (best.1.choices.map (mask &&& ·)).eraseDups.all (maskSteps fuel best.2))

def covers_bitmask (axes : List StarAxis) (boxes : StarBoxes) :=
  let live := starPrefix axes
  maskSteps live.length (live.map (compileAxis boxes)) (2^boxes.length-1)

def admissible (s : Stmt) (o : Bool) (p : Array Int) : Bool := Id.run do
  if !o then return true
  for d in [:s.axes.size] do
    if p[d]! ≤ s.axes[d]!.lo || p[d]! ≥ s.axes[d]!.hi then return false
  let ds := List.range (s.axes.size-1)
  let axes := ds.map fun i => (i,s.axes[i+1]!.star p[i+1]!)
  for j in s.axes[0]!.star p[0]! do
    let boxes := (List.range s.words.size).map fun w =>
      (ds.map fun i => cut s o (i+1) w j).toArray
    if !covers_bitmask axes boxes then return false
  return true

def leafEdges (s : Stmt) (o : Bool) (active : Array Bool) (l h : Int) : Array Edge := Id.run do
  let m := s.words.size
  let mut boxes : Array (Box (Dim s)) := #[]
  let mut es := #[]
  for i in [:2*m] do
    let box := cell s o (if i < m then l else h) (i%m)
    boxes := boxes.push box
    if decide (∀ i, (box i).a ≤ (box i).b) then
      es := es.push (i,i)
      for j in [:i] do
        if decide (∀ i, (boxes[j]! i).a ≤ (boxes[j]! i).b) && touch o boxes[j]! box then es := es.push (j,i)
      for j in [:s.pins.size] do
        if active[j]! && containsPt box s.pins[j]! then es := es.push (i,2*m+j)
  return es
end RN
