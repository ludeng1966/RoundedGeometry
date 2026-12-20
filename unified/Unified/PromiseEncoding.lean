import Unified.PromiseBits
import Unified.PromiseWidths

/-!
A bit string with a unary format header, four triples of binary rationals
and an explicit sequence of pairs of finite rank intervals. The reader
gets no formula, scale, critical value, or externally chosen bit width.
-/
open Lean.Grind Std
namespace Unified
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
open RN Wiring Wiring.Frame Margin
namespace Rails
variable {f : Formula} {t : Nat} {e : K}

open Pillar
namespace Endpoint
attribute [local instance] Semiring.natCast Ring.intCast
variable {p q : Site} {k l x z : Int} {j : Nat} {v : Port} {b c : Bool}

open Bits

abbrev Header := Nat × Int × Int
abbrev Point := Rat × Rat × Rat
abbrev Record4 := Int × Int × Int × Int
abbrev Positions := (Point × Point) × (Point × Point)
abbrev Fields := Header × Positions × List Record4

def headerCode := pair unary (pair (signed unary) (signed unary))
def pointCode := pair rational (pair rational rational)
def numberCode := signed binary
def rowCode := pair numberCode (pair numberCode (pair numberCode numberCode))
def positionsCode := pair (pair pointCode pointCode) (pair pointCode pointCode)
def fieldCode := pair headerCode (pair positionsCode (sequence rowCode))

def pointData (x : VecD Rat 3) : Point := (x 0,x 1,x 2)
def unpackPoint (p : Point) : VecD Rat 3 := triple p.1 p.2.1 p.2.2

def rowData (f : Formula) (w : Word) : Record4 :=
  (rank f w.horiz.lo,rank f w.horiz.hi,rank f w.vert.lo,rank f w.vert.hi)

def formatData (F : Rank.Format) : Header := (F.p,F.lo,F.hi)

def positions (f : Formula) : Positions :=
  ((pointData (instance3 f).lo,pointData (instance3 f).hi),
    (pointData (fixed f false),pointData (fixed f true)))

def fields (f : Formula) : Fields :=
  (formatData (Fmt f),positions f,(table f).map (rowData f))

def emitBits (f : Formula) : Stream := fieldCode.put (fields f)

structure Instance where
  body : Program 3
  source : VecD Rat 3
  target : VecD Rat 3

def instanceOf (f : Formula) : Instance :=
  ⟨instance3 f,fixed f false,fixed f true⟩

def readFormat (u : Header) : Option Rank.Format :=
  if a : 2 ≤ u.1 then
    if b : u.2.1 ≤ u.2.2 then some ⟨u.1,u.2.1,u.2.2,a,b⟩ else none
  else none

def readRow (F : Rank.Format) (r : Record4) : List (Unified.Gate 3) :=
  [⟨0,1,F,r.1,r.2.1⟩,⟨0,2,F,r.2.2.1,r.2.2.2⟩]

def unpack (F : Rank.Format) (v : Positions) (ws : List Record4) : Instance :=
  ⟨⟨fun _ => F,unpackPoint v.1.1,unpackPoint v.1.2,ws.map (readRow F)⟩,
    unpackPoint v.2.1,unpackPoint v.2.2⟩

/-- A syntactic reader. Promise membership separately demands StarBox. -/
def readBits3 (s : Stream) : Option Instance := do
  let (u,[]) ← fieldCode.get s | none
  let F ← readFormat u.1
  return unpack F u.2.1 u.2.2

theorem format_inverse (F : Rank.Format) : readFormat (formatData F) = some F := by
  simp [readFormat,formatData,F.prec,F.valid]

theorem point_inverse (x : VecD Rat 3) : unpackPoint (pointData x) = x := by
  funext i
  refine each (P:=fun i => unpackPoint (pointData x) i = x i) rfl rfl rfl i

theorem row_inverse (f : Formula) :
    (table f |>.map (rowData f)).map (readRow (Fmt f)) = (instance3 f).words := by
  rw [List.map_map]
  rfl

theorem unpack_inverse (f : Formula) :
    unpack (Fmt f) (positions f) ((table f).map (rowData f)) = instanceOf f := by
  simp only [unpack,positions,point_inverse,row_inverse]
  rfl

theorem roundtrip (f : Formula) : readBits3 (emitBits f) = some (instanceOf f) := by
  have decoded := fieldCode.inverse (fields f) []
  rw [List.append_nil] at decoded
  rw [readBits3,emitBits,decoded]
  have z := format_inverse (Fmt f)
  simp [fields,z,unpack_inverse]


end Endpoint
end Rails
end Unified
