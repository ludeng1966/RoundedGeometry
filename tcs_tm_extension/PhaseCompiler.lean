import PhaseDispatch

/-! The computational compiler returns a plan of unit leaves.
Its cost counts each recursive dispatch and the arithmetic, grid
searches, list scans, schedule and assembly used at that call. -/
open Unified
namespace Wiring.Phase.Guards.Front.Cost
open Unified.Rails.Endpoint Unified.Rails.Endpoint.Upper
open Wiring.Phase.Slices
variable {I : Instance} {s : Bits.Stream} {n : Nat} {σ : Bool} {F : Rank.Format}
variable {w : Nat} {r x y : Int} {c : Rule} {j k : Nat}
open Serial
open DAG Input
variable {g : Input} {a m t e p N C : Nat} {S : List Nat}

def decidePlan (w : Nat) (g : Input) (m : Nat) (R : List Run) (k d : Nat) :=
  let c := chooseCells w m R.length k d
  let z := if c.1 then sweepBuild 0 m else batch (segmentCells w g k d) R
  (z.1,c.2+z.2+R.length+2)

theorem decide_plan (h : readBits3 s = some I) (ok : I.Legal) :
    let n := s.length
    let w := width n
    let g := extract I
    let m := H I
    let z := decidePlan w g m (g.runs m) (steps m) (g.D m)
    z.1 = skeleton (g.build m) ∧
    z.2 ≤ chooseMax n w + g.compilerJobs m*jobMax n w + runMax n + 2 := by
  have l := room s.length
  have k : steps (H I) ≤ width s.length := by
    have := (passes h ok).1; unfold width;omega
  have p : 2 ≤ jobMax s.length (width s.length) := by unfold jobMax;omega
  have t := batch_ok (segment_cells h ok l _ (depth I) k) p _ (contained I)
  have g := sweep_build (extract I) (H I) (Nat.le_trans (show 1≤2 by decide) p) 0 (H I) (by omega)
  have u := choose_cells h ok
  have b := span_bound h ok
  unfold goalCost at u
  unfold spans at b u
  unfold depth Input.D at t
  unfold depth Input.D at u
  simp only [decidePlan,u.1,decide_eq_true_eq,build,compilerJobs,Input.D]
  split
  · exact ⟨g.1,Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add u.2 g.2) b) _⟩
  exact ⟨t.1,Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add u.2 t.2) b) _⟩

def makePlan (w : Nat) (g : Input) (m : Nat) : Labor :=
  if m=0 then (.seam (),1) else
    let R := initial w g m
    let d := heightCells w g R.1
    let k := binaryLength w w m
    let z := decidePlan w g m R.1 k.1 d.1
    (z.1,R.2+d.2+k.2+z.2+1)

def prepareMax (n w : Nat) :=
  firstMax n w + (1+runMax n*heightPrice n w) + (1+w*(2*w+3)) + chooseMax n w + runMax n + 3

def compilerMax (n w d : Nat) := prepareMax n w + (4*d+1)*jobMax n w

theorem compiler_ok (h : readBits3 s = some I) (ok : I.Legal) :
    let w := width s.length
    (makePlan w (extract I) (H I)).1 = skeleton (plan I) ∧
    (makePlan w (extract I) (H I)).2 ≤ compilerMax s.length w (plan I).cost := by
  let w := width s.length
  have l := room s.length
  have u := initial_ok h ok l
  have v := height_cells h ok l (contained I)
  have k := binary_length (show 2≤w by unfold w width;omega)
    (Nat.lt_trans (Nat.lt_succ_self _) (y_bits h ok l)) (Nat.le_refl _)
  have a := decide_plan h ok
  by_cases z : H I=0
  · simp only [makePlan,plan,z,↓reduceIte,skeleton,compilerMax,prepareMax]
    exact ⟨trivial,by omega⟩
  have e := Nat.mul_le_mul_right (jobMax s.length w) ((extract I).compiler_fit (H I))
  have f := Nat.mul_le_mul_right (heightPrice s.length w) (span_bound h ok)
  unfold spans at f
  unfold w at *
  simp only [makePlan,plan,z,↓reduceIte,u.1,v.1,k.1,compilerMax,prepareMax]
  exact ⟨a.1,by unfold Input.D at a;omega⟩

end Wiring.Phase.Guards.Front.Cost
