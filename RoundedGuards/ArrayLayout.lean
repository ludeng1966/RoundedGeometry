import QuantifierPillars
import Walk

namespace Wiring

/-- The normalized prefix is indexed from the inside out. Index zero
corresponds to x₁. universal j represents the gate at column j+1. -/
structure Formula where
  n : Nat
  m : Nat
  depth : 0 < n
  pairs : 2 ≤ m
  even : m % 2 = 0
  universal : Nat → Bool
  outer : universal (n-1) = false
  variableAt : Nat → Nat → Nat
  positive : Nat → Nat → Bool
  scope : ∀ c, c < m → ∀ i, i < 3 → variableAt c i < n

inductive Port where
  | low | mid | high
  deriving DecidableEq
inductive Gate where
  | low | toMid | fromMid | high
  deriving DecidableEq

/-- A station, the near (false) or far (true) end of a clause, or the
dedicated return rail. End posts include their part of spacer rows. -/
inductive Post where
  | station (j : Nat) (side : Port)
  | clause (c : Nat) (far : Bool)
  | back
  deriving DecidableEq
inductive Bridge where
  | wire (j : Nat) (gate : Gate)
  | lane (c i : Nat)
  | bottom | top
  deriving DecidableEq

/-- The eight-row layout in *input ranks* at one live anchor. Only metric
separation of the named coordinates is specified. No incidence, component
or reachability assertion occurs in the data. -/
structure Layout (f : Formula) where
  col : Nat → Int
  farL : Int
  farR : Int
  nearR : Int
  retL : Int
  retR : Int
  order : ∀ j k, j < k → k ≤ f.n → col k + 2 ≤ col j
  far : farL ≤ farR
  gap : farR + 2 ≤ col f.n
  near : col 0 ≤ nearR
  space : nearR + 2 ≤ retL
  ret : retL ≤ retR

def H (f : Formula) : Int := 16*((f.n:Int)+2)
def t (f : Formula) (j : Nat) : Int := 8*((f.n:Int)+2-(j:Int))
def bottom (f : Formula) : Int := -8*(f.m:Int)-6
def row (c : Nat) : Int := -8-8*(c:Int)
def shift (f : Formula) := H f + 8*(f.m:Int) + 40

def Port.lo (f : Formula) (j : Nat) : Port → Int
  | .low => 0
  | .mid => t f j
  | .high => H f - t f (j+1)
def Port.hi (f : Formula) (j : Nat) : Port → Int
  | .low => t f (j+1)
  | .mid => H f - t f j
  | .high => H f

def Gate.parent : Gate → Port
  | .low => .low
  | .high => .high
  | _ => .mid
def Gate.child : Gate → Port
  | .low | .fromMid => .low
  | .toMid | .high => .high
def Gate.inner : Gate → Bool
  | .low | .toMid => true
  | .fromMid | .high => false
def Gate.height (f : Formula) (j : Nat) : Gate → Int
  | .low => 0
  | .toMid => H f - t f (j+1)
  | .fromMid => t f (j+1)
  | .high => H f

def ValidPost (f : Formula) : Post → Prop
  | .station j a => j ≤ f.n ∧ (a = .mid → 0 < j ∧ f.universal (j-1) = true)
  | .clause c _ => c < f.m
  | .back => True

def ValidBridge (f : Formula) : Bridge → Prop
  | .wire j g => j < f.n ∧ (g.parent = .mid → f.universal j = true)
  | .lane c i => c < f.m ∧ i ≤ 3
  | .bottom | .top => True

def seam (f : Formula) (c : Nat) (far : Bool) : Bool :=
  decide (c+1 < f.m) && (far == decide (c%2 = 0))

/-- The first near post includes the feed to row zero. -/
def low (f : Formula) : Post → Int
  | .station j a => Port.lo f j a
  | .clause c b => row c - 6 - (if seam f c b then 1 else 0)
  | .back => bottom f
def high (f : Formula) : Post → Int
  | .station j a => Port.hi f j a
  | .clause c b => if c = 0 ∧ b = false then 0 else row c
  | .back => H f

variable {f : Formula}

def left (L : Layout f) : Post → Int
  | .station j _ => L.col j
  | .clause _ true => L.farL
  | .clause _ false => L.col 0
  | .back => L.retL
def right (L : Layout f) : Post → Int
  | .station j _ => L.col j
  | .clause _ true => L.farR
  | .clause _ false => L.nearR
  | .back => L.retR

def bridgeLeft (f : Formula) : Bridge → Post
  | .wire j g => .station (j+1) g.parent
  | .lane c _ => .clause c true
  | .bottom => .clause (f.m-1) false
  | .top => .station 0 .high

def bridgeRight : Bridge → Post
  | .wire j g => .station j g.child
  | .lane c _ => .clause c false
  | .bottom | .top => .back

def height (f : Formula) : Bridge → Int
  | .wire j g => Gate.height f j g
  | .lane c i => row c-2*(i:Int)
  | .bottom => bottom f
  | .top => H f

def west (L : Layout f) (b : Bridge) := right L (bridgeLeft f b)
def east (L : Layout f) (b : Bridge) := left L (bridgeRight b)
def InPost (L : Layout f) (p : Post) (x r : Int) :=
  ValidPost f p ∧ left L p ≤ x ∧ x ≤ right L p ∧ low f p ≤ r ∧ r ≤ high f p

/-- The endpoints are already occupied by posts. Bridge interiors exclude
only the actual missing ranks, even when two deletions leave a middle piece. -/
def InLink (L : Layout f) (b : Bridge) (x r : Int) :=
  ValidBridge f b ∧ west L b < x ∧ x < east L b ∧ r = height f b

def Next (x y : Int) := x-1 ≤ y ∧ y ≤ x+1
def Planar (x r y s : Int) := Next x y ∧ Next r s
def Side (x r y s : Int) := Planar x r y s ∧ (x = y ∨ r = s)

theorem Next.flip {x y : Int} (h : Next x y) : Next y x := by unfold Next at *; omega
theorem Planar.flip {x r y s : Int} (h : Planar x r y s) : Planar y s x r := ⟨h.1.flip,h.2.flip⟩

end Wiring
