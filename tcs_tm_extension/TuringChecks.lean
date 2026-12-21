import ReviewProofs

/-! Executable cross-checks. Each check is separate from the
universal results. -/
namespace TuringChecks
open Uniform Wiring.Rows
def words := (List.range 6).flatMap (fun k => (List.range (2^k)).map (digits k))
def choose : Machine :=
  [.test (more 1) 1 7,.test (high 1) 2 3,.move (.push 2 true) 4,
   .move (.push 2 false) 4,.move (.pop 1) 0]
def echo : Machine := (copy 0 2 3).machine
def odd : Machine := [.move (.pop 0) 1, .move (.pop 0) 2, .move (.pop 0) 3,
  .move (.push 2 false) 4, .move (.push 2 true) 5,.move (.pop 2) 6,.test (more 0) 7 8,
  .move (.pop 2) 8,.test (high 1) 9 10,.move (.push 2 true) 10]
def machines := [choose,echo,odd,[]]
def direct :=  machines.all fun p => (words.take 15).all fun x =>
  let y := x.reverse
  (List.range 26).all fun k =>
    TM.answer (TM.compile p) (2*k) x y == readOut p k x y &&
    TM.accepts (TM.compile p) (2*k) x y == accept p k x y
def simulation := machines.all fun p => words.all fun x =>
  let y := x.reverse
  (List.range 57).all fun k =>
    let t := TM.readForward (TM.compile p) (2*k) x y
    let w := TM.stackForward p k x y
    t.output == w && t.read.getD false == w.headD false
def copying := words.all fun x =>
  TM.answer (TM.compile echo) (2*(x.length*9+2)) x [] == x &&
  TM.answer (TM.compile choose) 82 [] x == x.reverse
def cells := (List.range 32).all fun x => (List.range 32).all fun y =>
  let a := Uniform.scan false (binary x) (binary y) 5
  let b := Uniform.scan true (binary x) (binary y) 5
  val (a.2++[a.1]) == x+y && (b.1 == decide (x<y)) && val (if b.1 then [] else b.2)==x-y
def model (p : Machine) := (List.range 6).all fun k =>
  let q := fun _ : Nat => k
  let t := fun _ : Nat => 51
  paths p q t [] == TM.paths (TM.compile p) q (fun _ => 102) []
def assignments := (List.range 7).all fun k =>
  (List.range (2^k+2)).all fun n =>
    tally (k+1) (padded k (fun w => decide (val w < n))) == min (2^k) n
def sample : CNF where
  r := 3
  m := 3
  lit j i := ⟨i,decide (i=j)⟩
  vars := by decide
  nonempty := by decide
  bound := by intros;assumption
def literalCheck (a : CNF) :=
  let s := formulaCode a
  let r := front s
  let t := s.drop (r+1)
  let m := front t
  let p := t.drop (m+1)
  let l := markSize r
  r==a.r && m==a.m && (List.range m).all fun c => (List.range 3).all fun i =>
    let z := field (field p c (3*l)) i l
    z.headD false == (a.lit c i).prime && val z.tail == (a.lit c i).bit
def results := (direct && simulation,copying,cells,machines.all model,assignments,literalCheck sample)
#eval results
#eval (sample.K,sample.offset,chainCount (tight sample),
    sample.recover (chainCount (tight sample.dummy)))
#guard sample.recover (chainCount (tight sample.dummy)) == sample.K
#guard literalCheck sample
#guard paths choose (fun _ => 0) (fun _ => 10) [] == 0
#guard paths choose (fun _ => 5) (fun _ => 26) [] == 16
#print axioms Uniform.TM.two_pillars
#print axioms Uniform.TM.gap_barrier
#print axioms Uniform.TM.single_sharp_query
end TuringChecks
