import PhaseValidate

/-! Factor out the shared arithmetic data. The driver materializes the
three columns before creating the guard table and probe marks. All
row and probe calls below use only stored columns and integer gates. -/
open Lean.Grind Std RN open Unified
namespace Wiring.Phase.Guards.Front.Cost
open Unified.Rails.Endpoint Unified.Rails.Endpoint.Upper
open Wiring.Phase.Slices
variable {I : Instance} {s : Bits.Stream} {n : Nat} {σ : Bool} {F : Rank.Format}
open Wiring.Frame
variable {w : Nat}

structure Packed where
  data : Input
  faces : Fin 3 → Faces

def canonicalPack (I : Instance) : Packed := ⟨extract I,faces I⟩

def packRow (f : Fin 3 → Faces) : List (Unified.Gate 3) → List Rule
  | [u,v] => [lo (f 1).interval u.lo,hi (f 1).interval u.hi,
      lo (f 2).interval v.lo,hi (f 2).interval v.hi]
  | _ => []

def pack (I : Instance) (c : Fin 3 → Column) : Packed :=
  let f := fun i => (c i).face
  let a := (f 0).interval
  let m := 0::(a.b-a.a).toNat::marksAt a.a (c 0).src ++ marksAt a.a (c 0).dst
  ⟨⟨fmt I,a.a,I.body.words.flatMap (packRow f),m⟩,f⟩

theorem pack_ok (I : Instance) : pack I (column I) = canonicalPack I := by
  have e : packRow (faces I) = rows I := by
    funext r
    match r with
    | [] => rfl
    | [_] => rfl
    | [_,_] => rfl
    | _::_::_::_ => rfl
  have a : (faces I 0).interval.a = start I 0 := rfl
  simp only [pack,column,e,a,marks_ok]
  rfl

def calcSide (w : Nat) (p : Packed) (j : Nat) (t : Fin 3) (u : Unified.Gate 3) :=
  let a := (p.faces t).interval
  let x := rankCells w p.data (lo a u.lo) j
  let y := rankCells w p.data (hi a u.hi) j
  ((⟨x.1,y.1⟩ : Seg),x.2+y.2)

def calcBox (w : Nat) (p : Packed) (I : Instance) (a : Tag I) :=
  let g := gates I a.2
  let y := Serial.add w p.data.origin a.1
  let x := calcSide w p a.1 1 g.1
  let z := calcSide w p a.1 2 g.2
  (triple (⟨y.1,y.1⟩ : Seg) x.1 z.1,y.2+x.2+z.2)

theorem calc_box (w : Nat) (ok : I.Legal) (a : Tag I) :
    calcBox w (canonicalPack I) I a = timedBox w ok a := rfl

def calcModel (w : Nat) (p : Packed) (I : Instance) (v : VecD Int 3) :=
  let j := (v 0-p.data.origin).toNat
  let R := scan (fun i => calcBox w p I (j,i)) (rowList I)
  (R.1.any (fun B => (List.finRange 3).all fun t => (B t).has (v t)),R.2)

theorem calc_model (w : Nat) (ok : I.Legal) :
    calcModel w (canonicalPack I) I = modelCells w ok := rfl

def calcProbe (w : Nat) (I : Instance) (p : Packed) (c : Fin 3 → Column) (σ b : Bool) :=
  let u := scan (calcModel w p I) (pointSamples c σ b)
  ((!σ || within c b) && u.1.all id,u.2)

def loadAll (w : Nat) (I : Instance) (σ : Bool) (p : Packed) (c : Fin 3 → Column) :=
  let a := calcProbe w I p c σ false
  let b := calcProbe w I p c σ true
  let f := (c 0).face.interval
  let u : Palette := ⟨fun t => (c t).face,fun x t => (c t).options σ x,(a.1,b.1),(f.b-f.a).toNat⟩
  (u,a.2+b.2+20*(I.body.words.length+1)+100)

theorem load_all (w : Nat) (ok : I.Legal) (σ : Bool) (c : Fin 3 → Column) :
    loadAll w I σ (canonicalPack I) c = loaded w ok σ c := rfl

end Wiring.Phase.Guards.Front.Cost
