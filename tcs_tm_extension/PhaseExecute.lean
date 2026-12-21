import PhasePack

/-! The driver has no proof arguments. It computes a stored profile,
a unit-leaf plan, the traversal and the final result with clocks. -/
open Lean.Grind Std RN open Unified
namespace Wiring.Phase.Guards.Front.Cost
open Unified.Rails.Endpoint Unified.Rails.Endpoint.Upper
open Wiring.Phase.Slices
variable {I : Instance} {s : Bits.Stream} {n : Nat} {σ : Bool} {F : Rank.Format}
open Stack Meter
variable {w : Nat}

def calcEntry (w : Nat) (p : Packed) (I : Instance) (σ : Bool) (z : Palette) (a : Tag I) :=
  let t := calcBox w p I a
  (capture z σ a.1 t.1,t.2)

def calcPacket (w : Nat) (p : Packed) (I : Instance) (σ : Bool) (z : Palette) (j : Nat) :=
  let l := scan (fun i => calcEntry w p I σ z (j,i)) (rowList I)
  let r := scan (fun i => calcEntry w p I σ z (j+1,i)) (rowList I)
  let k := baseClock (rowList I) (ask σ z (get (I:=I) l.1 r.1))
  Packet.mk 1 (some k.1) (l.2+r.2+k.2+2*(I.body.words.length+1)+1)

theorem calc_packet (w : Nat) (ok : I.Legal) (σ : Bool) (z : Palette) :
    calcPacket w (canonicalPack I) I σ z = packet w ok σ z := rfl

def calcCore (w : Nat) (p : Packed) (I : Instance) (σ : Bool) (z : Palette) (P : DAG.Plan Unit) :=
  let x := tour (rowList I) w (calcPacket w p I σ z) 0 P
  let y := finalize (rowList I) w x.val
  (y.1,x.cells+y.2)

theorem calc_core (w : Nat) (ok : I.Legal) (σ : Bool) (z : Palette) :
    calcCore w (canonicalPack I) I σ z (skeleton (plan I)) = core w ok σ z := by
  simp only [calcCore,calc_packet w ok,skeleton_run,core]

def execute (n : Nat) (I : Instance) (σ : Bool) :=
  let w := width n
  withMemo (columnCells w n I) fun t =>
    let c := fun i => (t i).1
    let p := pack I c
    let z := loadAll w I σ p c
    let a := z.2+(t 0).2+(t 1).2+(t 2).2+4
    let P := makePlan w p.data z.1.limit
    let g := calcCore w p I σ z.1 P.1
    (g.1,a+P.2+g.2+I.body.words.length+10)

def executionMax (n d : Nat) :=
  let w := width n
  setupMax n w + compilerMax n w d + coreMax n w d + n+10

theorem execute_ok (h : readBits3 s = some I) (ok : I.Legal) (σ : Bool) :
    (execute s.length I σ).1 = solve ok σ ∧
    (execute s.length I σ).2 ≤ executionMax s.length (plan I).cost := by
  let n := s.length
  let w := width n
  have l := wide s.length
  have a := setup_ok h ok l σ
  have b := compiler_ok h ok
  have d := core_ok h ok l σ
  have e := fun t => (column_cells h ok l t).1
  have v : (canonicalPack I).data = extract I := rfl
  have g : (palette I σ).limit = H I := rfl
  simp only [setup,withMemo_eq,e] at a
  simp only [execute,withMemo_eq,e,pack_ok,load_all _ ok,a.1,v,g,b.1,calc_core _ ok,executionMax]
  exact ⟨d.1,Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add a.2 b.2) d.2)
    (Nat.le_of_lt (rows_le h))) _⟩

end Wiring.Phase.Guards.Front.Cost
