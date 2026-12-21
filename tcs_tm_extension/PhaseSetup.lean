import PhaseBracket

/-! Generate the three axis clips and pin coordinates in one pass.
The two flags indicating strict membership refer to the rational
box, before checking any incident guard. -/
open Lean.Grind Std RN open Unified
namespace Wiring.Phase.Guards.Front.Cost
open Unified.Rails.Endpoint Unified.Rails.Endpoint.Upper
open Wiring.Phase.Slices
variable {I : Instance} {s : Bits.Stream} {n : Nat} {σ : Bool} {F : Rank.Format}
variable {w : Nat} {b : Bool}

structure Column where
  face : Faces
  src : Bracket
  dst : Bracket
  withinSrc : Bool
  withinDst : Bool

def column (I : Instance) (t : Fin 3) : Column :=
  ⟨faces I t,canonical (fmt I) (I.source t),canonical (fmt I) (I.target t),
    decide (I.body.lo t < I.source t ∧ I.source t < I.body.hi t),
    decide (I.body.lo t < I.target t ∧ I.target t < I.body.hi t)⟩

def columnCells (w n : Nat) (I : Instance) (t : Fin 3) :=
  let lo := I.body.lo t
  let hi := I.body.hi t
  let x := I.source t
  let y := I.target t
  let a := bracket w n (fmt I) lo
  let c := bracket w n (fmt I) hi
  let d := bracket w n (fmt I) x
  let e := bracket w n (fmt I) y
  let h := less w lo hi
  let p := less w lo x
  let q := less w x hi
  let r := less w lo y
  let u := less w y hi
  let f : Faces := ⟨⟨a.1.rank,max a.1.rank c.1.rank,by omega⟩,h.1,c.1.left.2,a.1.right.1⟩
  (Column.mk f d.1 e.1 (p.1 && q.1) (r.1 && u.1),a.2+c.2+d.2+e.2+h.2+p.2+q.2+r.2+u.2+5)

def columnMax (n w : Nat) := 4*bracketMax w n + 5*lessMax w + 5

theorem column_cells (h : readBits3 s = some I) (ok : I.Legal) (l : Large s.length w) (t : Fin 3) :
    (columnCells w s.length I t).1 = column I t ∧
    (columnCells w s.length I t).2 ≤ columnMax s.length w := by
  obtain ⟨g,j,x,y⟩ := input_bound h t
  have p : formatCharge (fmt I) ≤ s.length := read_charge h 0
  have data := (legal_parts ok).2.2 t
  have a := bracket_ok p l g data.1
  have c := bracket_ok p l j data.2.1
  have d := bracket_ok p l x (pin_data ok false t).2.2
  have e := bracket_ok p l y (pin_data ok true t).2.2
  have i := less_ok l g j
  have f := less_ok l g x
  have k := less_ok l x j
  have z := less_ok l g y
  have u := less_ok l y j
  constructor
  · have ord : quickIndex (fmt I) (I.body.lo t) ≤ quickIndex (fmt I) (I.body.hi t) :=
      start_stop ok t
    simp only [columnCells,a.1,c.1,d.1,e.1,i.1,f.1,k.1,z.1,u.1,
      column,faces,box,start,stop,canonical,Int.max_eq_right ord,Bool.decide_and]
  dsimp only [columnCells,columnMax]
  omega

def Column.coord (c : Column) (b : Bool) := if b then c.dst else c.src
def Column.inside (c : Column) (b : Bool) := if b then c.withinDst else c.withinSrc

def Column.options (c : Column) (σ b : Bool) :=
  if σ then (c.coord b).candidates else [(c.coord b).rank]

theorem coord_ok (I : Instance) (t : Fin 3) (b : Bool) :
    (column I t).coord b = canonical (fmt I) (pin I b t) := by cases b <;> rfl

theorem options_ok (I : Instance) (t : Fin 3) (σ b : Bool) :
    (column I t).options σ b = pins I σ b t := by
  rw [Column.options,coord_ok,candidates_ok]
  rfl

def within (c : Fin 3 → Column) (b : Bool) := (List.finRange 3).all fun t => (c t).inside b

theorem within_ok (I : Instance) (b : Bool) : within (column I) b = strictPin I b := by
  apply Bool.eq_iff_iff.mpr
  cases b <;> simp [within,Column.inside,column,strictPin,pin]

def pointSamples (c : Fin 3 → Column) (σ b : Bool) :=
  let A := fun t => (c t).options σ b
  if !σ || within c b then
    (A 0).flatMap fun k => (A 1).flatMap fun x => (A 2).map fun z => Frame.triple k x z
  else []

theorem point_samples (I : Instance) (σ b : Bool) :
    pointSamples (column I) σ b = samples I σ b := by
  cases σ
  · simp only [pointSamples,options_ok,pins,Bool.not_false,Bool.false_eq_true,
      Bool.true_or,↓reduceIte,samples,List.flatMap_cons,List.flatMap_nil,List.map_cons,
      List.map_nil,List.append_nil,triple_eta]
  simp only [pointSamples,options_ok,pins,within_ok,Bool.not_true,Bool.false_or,↓reduceIte,
    samples,star]

def modelProbe (w : Nat) (ok : I.Legal) (c : Fin 3 → Column) (σ b : Bool) :=
  let u := scan (modelCells w ok) (pointSamples c σ b)
  ((!σ || within c b) && u.1.all id,u.2)

theorem model_probe (w : Nat) (ok : I.Legal) (σ b : Bool) :
    modelProbe w ok (column I) σ b = pinCells w ok σ b := by
  simp only [modelProbe,pinCells,point_samples,within_ok]

def loaded (w : Nat) (ok : I.Legal) (σ : Bool) (c : Fin 3 → Column) :=
  let a := modelProbe w ok c σ false
  let b := modelProbe w ok c σ true
  let f := (c 0).face.interval
  let p : Palette := ⟨fun t => (c t).face,fun x t => (c t).options σ x,(a.1,b.1),(f.b-f.a).toNat⟩
  (p,a.2+b.2+20*(I.body.words.length+1)+100)

def setup (w n : Nat) (ok : I.Legal) (σ : Bool) :=
  withMemo (columnCells w n I) fun T =>
    let z := loaded w ok σ fun t => (T t).1
    (z.1,z.2 + (T 0).2 + (T 1).2 + (T 2).2 + 4)

def setupMax (n w : Nat) := 16*(n*boxMax n w)+20*(n+1)+104+3*columnMax n w

theorem setup_ok (h : readBits3 s = some I) (ok : I.Legal) (l : Large s.length w) (σ : Bool) :
    (setup w s.length ok σ).1 = palette I σ ∧
    (setup w s.length ok σ).2 ≤ setupMax s.length w := by
  have m := column_cells h ok l
  have f := pin_cells h ok l σ false
  have g := pin_cells h ok l σ true
  have := rows_le h
  have := (m 0).2; have := (m 1).2; have := (m 2).2
  have e (t) := (m t).1
  simp only [setup,withMemo_eq,e,loaded,
    model_probe,options_ok,setupMax,f.1,g.1]
  exact ⟨rfl,by omega⟩

end Wiring.Phase.Guards.Front.Cost
