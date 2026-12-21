import ReviewProofs

/-! All formula codes up to ten bits, direct assignment enumeration,
free-variable inversion, precision thresholds and failed decodings. -/
namespace GeneratorChecks
open Uniform Wiring.Rows Uniform.Generator

def exampleCNF (r m k : Nat) : CNF where
  r := r+1
  m := m+1
  lit j i :=
    let v := k / (2*(r+1))^(3*j+i)
    ⟨v/2 % (r+1),decide (v%2=1)⟩
  vars := Nat.succ_pos _
  nonempty := Nat.succ_pos _
  bound := by intro _ _ _ _; exact Nat.mod_lt _ (Nat.succ_pos _)

def minWords := (List.range 11).flatMap fun n => (List.range (2^n)).map (digits n)

def wordChecks :=
  let allowed := (List.range 8).map (fun k => formulaCode (exampleCNF 0 0 k))
  minWords.all fun x =>
    isFormula x == allowed.contains x &&
    (!isChain x) && Generator.total x == 0 && (isFormula x || Generator.models x == 0)

def direct (a : CNF) :=
  let losses := (List.range (2^a.r)).map fun n =>
    let w := fun i => decide (n/2^i % 2 = 1)
    ((List.range a.m).filter (fun c => !(a.clause c w))).length
  let survivors := (losses.filter (· == 0)).length
  let isolated := (losses.map (· - 1)).sum
  (survivors,isolated + (if survivors==0 then 2 else 1))

def exercise (a : CNF) :=
  let u := formulaCode a
  let z := tight a
  let w := chainCode z
  let expected := direct a
  let f := Generator.models u
  let v := Generator.total w
  let bad := [false,true] ++ (header (z.frac-1) ++ u)
  let good := [false,true] ++ (header (z.frac+1) ++ u)
  isFormula u && isChain w && f == expected.1 && v == expected.2 &&
    a.recover (Generator.total (chainCode (tight a.dummy))) == f &&
    !(isChain bad) && Generator.total bad == 0 &&
    isChain good && Generator.total good == v

def family (r m : Nat) :=
  (List.range ((2*(r+1))^(3*(m+1)))).all fun k => exercise (exampleCNF r m k)

def broken :=
  let a := exampleCNF 1 1 42
  let p := formulaCode a
  let prefixBits := [false,true] ++ header (tight a).frac
  let w := chainCode (tight a)
  let wrong := header 2 ++ (header 2 ++ ([true,true,true] ++ (payload a).drop 3))
  [[],w.tail,w.take (w.length-1),w++[true],[true,true] ++ w.tail.tail,
    [false,false]++w.tail.tail, prefixBits++wrong].all (fun t => !isChain t &&
      Generator.total t == 0) &&
  [[],wrong,p.tail,p.take (p.length-1),p++[false]].all (fun t => !isFormula t &&
    Generator.models t == 0)

#eval (wordChecks,family 0 0,family 0 1,family 1 0,family 1 1,broken)
#eval (minWords.length,(minWords.filter isFormula).length,(minWords.filter isChain).length)
#print axioms Uniform.TM.counting_class
#print axioms Uniform.TM.two_pillars_total
#print axioms Uniform.TM.signed_iff
#print axioms Uniform.TM.full_signed_iff
#print axioms Uniform.TM.Metric.trans
#print axioms Uniform.Generator.tests
end GeneratorChecks
