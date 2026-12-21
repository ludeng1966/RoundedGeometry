import ReviewProofs

/-! A direct read-back test of the packed DAG plus its array-based
interpreter. The large examples share billions of seams. -/
namespace NodeChecks
open Wiring.Phase.Guards Wiring.Phase.Guards.Front Wiring.Phase.Slices
open Unified.Rails.Endpoint
def origin : Point := (0,0,0)
def hi : Point := (1/16,5/16,5/16)
def point := fieldCode.put ((3,0,3),((origin,origin),(origin,origin)),[(0,0,0,0)])
def empty := fieldCode.put ((3,0,3),((origin,hi),(origin,origin)),[])
def corner := fieldCode.put ((3,0,3),(((-1/16,-1/16,-1/16),hi),
  (origin,(0,1/4,1/4))),[(0,0,0,0),(1,1,1,1)])
def bad := fieldCode.put ((3,0,3),((origin,origin),(origin,origin)),[(1,0,0,0)])

def active (p : Nat) (n : Rat) :=
  let b := (2:Int)^(p-1)
  let a := 4*b+b/2
  let c := 6*b+b/2
  let x : Point := (0,8,32)
  let y : Point := (n,15,60)
  fieldCode.put ((p,0,12),((x,y),(x,y)),[(a,a,c,c)])

def bridge (p : Nat) : Bits.Stream :=
  let b := (2:Int)^(p-1)
  let a := 4*b + b/2
  let c := 6*b + b/2
  let x : Point := (0,8,32)
  let y : Point := (1,15,60)
  let i : Point := (1/4,47/4,191/4)
  let j : Point := (3/4,45/4,189/4)
  fieldCode.put ((p,0,12),((x,y),(i,j)),[(a,a,c,c)])

def ready (n i : Nat) : Graph.Node → Bool
  | .load j => decide (j<n)
  | .combine a b => decide (a≤i ∧ b≤i)

def doubleGate : Graph.Node → Bool
  | .load _ => false
  | .combine a b => a == b && a != 0

def recover (w : Bits.Stream) : Option (Bool × Nat × Nat × Nat × Nat × Output × Output) := do
  let I ← readBits3 w
  let r ← circuitBits w
  let v ← circuitStream w
  let t := Graph.read (w.length + 2) v
  let n := t.code.size
  let check := r == t && t.addr == n && n == (plan I).cost && v.length == n*(2*w.length+5) &&
    (List.range n).all (fun i => ready (lengthY I) i (t.code[i]?.getD (.load (lengthY I))))
  return (check,H I,n,v.length,(t.code.toList.filter doubleGate).length,
    replay I false t,replay I true t)

#eval [[],bad,empty,point,corner,active 5 1].map recover
#eval recover (active 32 1)
#eval recover (bridge 32)
#print axioms Uniform.TM.phase_dag
#print axioms Wiring.Phase.Guards.Front.stream_ok
#print axioms Wiring.Phase.Guards.Front.circuit_correct
#print axioms Wiring.Phase.Guards.Front.node_storage
#print axioms Uniform.Border.record_inj
end NodeChecks
