import CriticalLayers.StationAxes

/-! Local coordinates. The Boolean 'inside' selects either a common
lower face or separate interior channels. A room has no port test. -/
open Lean.Grind Std RN Unified
namespace CriticalLayers
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
variable {d : Nat}
open Wiring
namespace Station
variable {V J : Type} {n m : Nat} [DecidableEq V] [DecidableEq J]

structure Net (V J : Type) where
  arrows : List (V × V)
  nodup : arrows.Nodup
  different : ∀ i j, (i,j) ∈ arrows → i ≠ j
  reverse : ∀ i j, (i,j) ∈ arrows → (j,i) ∈ arrows
  port : V → V → J
  symmetric : ∀ i j, (i,j) ∈ arrows → port i j = port j i
  inside : Bool
  marked : V → V → Bool
  shared : ∀ i j, (i,j) ∈ arrows → marked i j = marked j i
  phase : J → Bool

def Net.live (G : Net V J) (i j : V) :=
  if G.inside then G.phase (G.port i j) else G.marked i j

omit [DecidableEq V] [DecidableEq J] in
theorem Net.live_rev {G : Net V J} {i j : V} (h : (i,j) ∈ G.arrows) :
    G.live i j = G.live j i := by rw [Net.live,Net.live,G.symmetric i j h,G.shared i j h]

def baseLo (K : Type) [Field K] (inside : Bool) : K := if inside then -8 else 0
def baseHi (K : Type) [Field K] (inside : Bool) : K := if inside then 8 else 12
def home (K : Type) [Field K] (inside : Bool) : K := if inside then 0 else 6
def hub (K : Type) [Field K] (inside : Bool) : K := if inside then 0 else 5/2
def rho (K : Type) [Field K] (inside : Bool) : K := if inside then 2 else 5/2

def gateLo (K : Type) [Field K] (inside : Bool) : K := if inside then -2 else 0
def gateHi (K : Type) [Field K] (inside : Bool) : K := if inside then 2 else 5

def Window (inside live : Bool) (r y : K) :=
  (gateLo K inside < y-r ∨ gateLo K inside = y-r ∧ live = true) ∧
  (y+r < gateHi K inside ∨ y+r = gateHi K inside ∧ (inside = false ∨ live = true))

def active (G : Net V J) (r : K) (i j : V) :=
  (i,j) ∈ G.arrows ∧
    (r < rho K G.inside ∨ r = rho K G.inside ∧ G.live i j = true)

def Linked (G : Net V J) (r : K) := Walk (active G r) (fun _ => True)

def InBox (L : Layout V J n m) (inside : Bool) (r : K) (x : VecD K (n+m+1)) :=
  (-3 ≤ x 0-r ∧ x 0+r ≤ 3) ∧
  (∀ i, -8 ≤ x (L.X i)-r ∧ x (L.X i)+r ≤ 24) ∧
  (∀ j, baseLo K inside ≤ x (L.Y j)-r ∧ x (L.Y j)+r ≤ baseHi K inside)

def Room (L : Layout V J n m) (r : K) (x : VecD K (n+m+1)) (i : V) :=
  ∀ k, k ≠ i → x (L.X k)+r < 6

def Lane (L : Layout V J n m) (G : Net V J) (r : K) (x : VecD K (n+m+1)) (i j : V) :=
  (i,j) ∈ G.arrows ∧ (∀ k, k ≠ i → k ≠ j → x (L.X k)+r < 6) ∧
    Window G.inside (G.live i j) r (x (L.Y (G.port i j)))

def Body (L : Layout V J n m) (G : Net V J) (r : K) (x : VecD K (n+m+1)) :=
  ∃ i, 10 < x (L.X i)-r ∧ (Room L r x i ∨ ∃ j, Lane L G r x i j)

def Region (L : Layout V J n m) (G : Net V J) (x : VecD K (n+m+1)) :=
  InBox L G.inside 0 x ∧ Body L G 0 x

def pin (K : Type) [Field K] (L : Layout V J n m) (inside : Bool) (i : V) :=
  L.pack (0:K) (fun k => if k=i then 16 else 0) (fun _ => home K inside)

def node (K : Type) [Field K] (L : Layout V J n m) (inside : Bool) (i : V) :=
  L.pack (0:K) (fun k => if k=i then 16 else 0) (fun _ => hub K inside)

def bend (K : Type) [Field K] (L : Layout V J n m) (inside : Bool) (i j : V) :=
  L.pack (0:K) (fun k => if k=i ∨ k=j then 16 else 0) (fun _ => hub K inside)

section scalar
variable {r z t w : K} {b q : Bool}
omit [DecidableEq V] [DecidableEq J]

theorem window_iff (n : 0 ≤ r) : Window b q r z ↔
    (∀ u, z-r ≤ u → u ≤ z+r → Window b q 0 u) := by
  unfold Window
  constructor
  · intro h u _ _; grind
  intro f
  have := f (z-r) (by grind) (by grind)
  have := f (z+r) (by grind) (by grind)
  grind

theorem window_point (h : Window b q r z) (a : z-r ≤ w) (c : w ≤ z+r) : Window b q 0 w := by
  unfold Window at *
  grind

theorem window_limits (l : Window b q 0 (z-r)) (u : Window b q 0 (z+r)) :
    Window b q r z := by unfold Window at *; grind

theorem window_bound (h : Window b q r z) :
    r < rho K b ∨ r = rho K b ∧ q = true := by
  unfold Window gateLo gateHi at h
  unfold rho
  cases b <;> simp at * <;> grind

theorem hub_window (h : r < rho K b ∨ r = rho K b ∧ q = true) :
    Window b q r (hub K b) := by
  unfold rho at h
  unfold Window gateLo gateHi hub
  cases b <;> simp at * <;> grind

theorem window_between (hz : Window b q r z) (hw : Window b q r w)
    (p : (z ≤ t ∧ t ≤ w) ∨ (w ≤ t ∧ t ≤ z)) : Window b q r t := by
  unfold Window at *
  grind

end scalar
end Station
end CriticalLayers
