import ReviewProofs

/-! Reproducible execution checks, separate from all proofs. -/
namespace ReviewChecks
open Wiring.Phase.Guards Wiring.Phase.Guards.Front
open Unified.Rails.Endpoint

def boxInput (p : Nat) : Bits.Stream :=
  let b := (2:Int)^(p-1)
  let a := 4*b + b/2
  let c := 6*b + b/2
  let x : Point := (0,8,32)
  let y : Point := (1,15,60)
  fieldCode.put ((p,0,12),((x,y),(x,y)),[(a,a,c,c)])

def stats (s : Bits.Stream) : Option (Nat × Nat × Nat × Nat) := do
  let ⟨I,P⟩ ← compileStream s
  let g := extract I
  return (H I, (g.runs (H I)).length, g.D (H I), P.cost)

#guard stats (boxInput 12) == some (2048,3,2,4096)
#guard stats (boxInput 32) == some (2147483648,3,2,512)
#guard (stats []).isNone && !Total.decideTotal false [] && !Total.decideTotal true []
#eval stats (boxInput 12)
#eval stats (boxInput 32)
#eval (fun s => (Total.decideTotal false s,Total.decideTotal true s,stats s)) []

def f : Rank.Format := ⟨3,0,3,by decide,by decide⟩
def ax : Axis := ⟨-4,4,by decide⟩
#guard Unified.quickIndex f (1/8) == 0 && Unified.quickIndex f (3/8) == 2
#guard rankAt f (lo ax 0) 0 == 0 && rankAt f (hi ax 0) 0 == 0
#guard rankAt f (lo ax 12) 0 == 5 && rankAt f (hi ax (-12)) 0 == -5

open Wiring.Rows Wiring.Rows.TwoPillars

def pair (s t : Bool) : CNF where
  r := 1
  m := 2
  lit c i := ⟨0,if c=0 then true else if i=0 then s else t⟩
  vars := by decide
  nonempty := by decide
  bound := by intros; exact Nat.le_refl 1

def diagnostic (A : CNF) :=
  (A.K,scan A A.m,(request A).eval CNF.K,A.recover ((request A.dummy).eval CNF.K))

#guard [pair false false,pair true true,pair false true,(pair false true).dummy].map diagnostic ==
  [(0,(2,4),2,0),(1,(2,4),2,1),(1,(1,4),1,1),(2,(2,8),1,2)]
#eval [pair false false,pair true true,pair false true,(pair false true).dummy].map diagnostic

end ReviewChecks
