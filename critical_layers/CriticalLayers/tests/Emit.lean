import CriticalLayers

/-! Executable fixtures only. Nothing in the proof library imports this file. -/
open RN Wiring Unified CriticalLayers.Station

namespace Fixtures
variable {d n m : Nat} {V J : Type} [DecidableEq V] [DecidableEq J]

def format (f : Rank.Format) := s!"{f.p},{f.lo},{f.hi}"
def vector (x : VecD Rat d) :=
  String.intercalate "," ((List.finRange d).map (fun i => toString (x i)))

def emit (name : String) (p : Program d) (pts : List (VecD Rat d)) : IO Unit := do
  IO.println s!"P\t{name}\t{d}\t{p.words.length}\t{vector p.lo}\t{vector p.hi}"
  IO.println ("F\t" ++ String.intercalate "\t" ((List.finRange d).map (fun i => format (p.input i))))
  for w in p.words do
    IO.println ("W\t" ++ String.intercalate "\t" (w.map fun g =>
      s!"{g.a.val},{g.b.val},{g.lo},{g.hi},{format g.output}"))
  for x in pts do IO.println ("Q\t" ++ vector x)

def network (name : String) (L : Layout V J n m) (H : Net V J) : IO Unit :=
  emit name (makeProgram L H) (L.stations.all.map (probe L H))

def pairs4 (mask : Nat) : Simple.Matrices (Fin 4) where
  edge := fun i j => decide ((i.val < 2) ≠ (j.val < 2))
  keep := fun i j => mask.testBit (min i.val j.val * 2 + max i.val j.val - 2)
  first := by intro i j; apply Bool.eq_iff_iff.mpr; rw [decide_eq_true_iff,decide_eq_true_iff]; exact ne_comm
  second := by intro i j; rw [Nat.min_comm,Nat.max_comm]

def phase4 (mask : Nat) :=
  { Six.alt id with phase := fun e => mask.testBit (2 * e.1.val + e.2.val) }

def draw (n : Nat) (ih : Nat → Nat → Bool) (sym : ∀ x y, ih x y = ih y x) :
    Simple.Matrices (Fin n) :=
  ⟨fun i j => ih i.val j.val,fun _ _ => true,fun _ _ => sym _ _,fun _ _ => rfl⟩

def ring5 : Simple.Matrices (Fin 5) :=
  draw 5 (fun i j => decide (i < 4 ∧ j < 4 ∧ (i+1=j ∨ j+1=i ∨ i+j=3)))
    (by intro i j; apply Bool.eq_iff_iff.mpr; rw [decide_eq_true_iff,decide_eq_true_iff]; omega)

def packed (n : Nat) (xs : List Nat) : IO Unit := do
  let f := fun i : Fin n => (⟨(xs[i.val]?.getD 0) % n,Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩ : Fin n)
  let ds := (Capacity.seats n).all
  let out := ds.map (fun i => toString (Capacity.assign f i).val)
  IO.println ("C\t" ++ String.intercalate "," (xs.map toString) ++ "\t" ++ String.intercalate "," out)

def visit (d : Nat) (xs : List Nat) (cap : Nat) : IO Unit := do
  packed xs.length xs
  match d with
  | 0 => pure ()
  | d+1 => for i in List.range (cap+1) do visit d (xs ++ [i]) (max cap (i+1))

end Fixtures
open Fixtures

def main : IO Unit := do
  emit "six-together" Six.together [Six.p 0,Six.p 1]
  emit "six-separate" Six.separate [Six.p 0,Six.p 1]
  emit "nine-together" (Six.test Six.single) [Six.pt Six.single 0,Six.pt Six.single 1]
  emit "nine-separate" (Six.test id) [Six.pt id 0,Six.pt id 1]
  emit "five-together" (Five.sample true) [Five.p,Five.q,Five.aux]
  emit "five-separate" (Five.sample false) [Five.p,Five.q,Five.aux]
  for mask in List.range 8 do
    let f := fun i : Fin 2 => if mask.testBit 2 then (0 : Fin 2) else i
    let b := fun i : Fin 2 => mask.testBit i.val
    emit s!"roof-{mask}" (Roof.compile f b) [Roof.pins 2 0,Roof.pins 2 1]
  for mask in List.range 16 do
    network s!"floor-{mask}" (Simple.layout (Deck.fin 4)) (Simple.net (Deck.fin 4) (pairs4 mask))
    network s!"phase-{mask}" Six.I (phase4 mask)
  network "triangle" (Simple.layout (Deck.fin 3))
    (Simple.net (Deck.fin 3) (draw 3 (fun _ _ => true) (fun _ _ => rfl)))
  network "ring-isolate" (Simple.layout (Deck.fin 5)) (Simple.net (Deck.fin 5) ring5)
  visit 5 [0] 1
