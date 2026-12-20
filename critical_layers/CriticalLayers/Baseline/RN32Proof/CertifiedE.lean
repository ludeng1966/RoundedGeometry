import RN32Proof.Fast.GuardProof
import RN32Proof.Fast.LeafSimulation
namespace RN

structure WitnessE (stmt : Stmt) (rail : Bool) where
  e : Entry
  valid : EntryExact stmt rail e.l e.h e.mask e.part

def certifyE (stmt : Stmt) (rail : Bool) (nonempty : emptyBox stmt rail = false)
    (active : Array Bool) (cached : active = stmt.pts.map (admissible stmt rail))
    (nodes : Array (WitnessE stmt rail)) (op : String) (mask : Nat) (lo hi src dst : Int)
    (ordered : lo ≤ hi) : Parse (WitnessE stmt rail × Array Edge × List Nat) := do
  let width := stmt.words.size
  if op == "L" then
    let span := spanY stmt rail
    let ⟨leaf⟩ ← ensure (src = -1 ∧ dst = -1 ∧ hi-lo = (if span.a = span.b then 0 else 1)) "leaf"
    let links := maskedEdges stmt rail active lo hi mask
    let part := leafSummary stmt links
    expect (lo%2) "odd"
    return (⟨⟨mask,lo,hi,part⟩,by
      have short : hi-lo ≤ 1 := by rw [leaf.2.2]; split <;> omega
      dsimp only [part,links]
      rw [cached]
      exact summary_leaf ordered short⟩,links,[])
  requireP (0 ≤ src && 0 ≤ dst) "reference"
  let some left := nodes[src.toNat]? | throw "left"
  let some right := nodes[dst.toNat]? | throw "right"
  let refs := [src.toNat,dst.toNat]
  if op == "A" then
    let ⟨shape⟩ ← ensure (left.e.l = lo ∧ left.e.h = hi ∧ right.e.l = lo ∧ right.e.h = hi ∧
      left.e.mask ||| right.e.mask = mask ∧ left.e.mask ≠ mask ∧ right.e.mask ≠ mask) "amalg"
    let ⟨pass⟩ ← rodCheck stmt rail lo hi left.e.mask right.e.mask nonempty
    return (⟨⟨mask,lo,hi,amalg width left.e.part right.e.part⟩,by
      have lhs := left.valid
      have rhs := right.valid
      rw [shape.1,shape.2.1] at lhs
      rw [shape.2.2.1,shape.2.2.2.1] at rhs
      change EntryExact stmt rail lo hi mask _
      rw [← shape.2.2.2.2.1]
      exact summary_amalg pass lhs rhs⟩,#[],refs)
  let ⟨child⟩ ← ensure (left.e.mask = mask ∧ right.e.mask = mask ∧ left.e.l = lo ∧
    lo < left.e.h ∧ right.e.l < right.e.h) "children"
  let part := fastJoinSummary width left.e.part right.e.part
  if op == "R" then
    let period := right.e.h-lo
    let ⟨shape⟩ ← ensure (right.e.l = lo ∧ hi-left.e.h = period) "append"
    let ⟨pass⟩ ← repeatCheck stmt rail mask lo hi period nonempty
    return (⟨⟨mask,lo,hi,part⟩,by
      have lhs := left.valid
      have rhs := right.valid
      have stop : left.e.h = hi-period := by have := shape.2; omega
      have endEq : right.e.h = lo+period := by unfold period; omega
      rw [child.1,child.2.2.1,stop] at lhs
      rw [child.2.1,shape.1,endEq] at rhs
      exact summary_repeat pass lhs rhs⟩,#[],refs)
  let ⟨shape⟩ ← ensure (op = "J" ∧ left.e.h = right.e.l ∧ right.e.h = hi) "join"
  return (⟨⟨mask,lo,hi,part⟩,by
    have lhs := left.valid
    have rhs := right.valid
    rw [child.1,child.2.2.1] at lhs
    rw [child.2.1,← shape.2.1,shape.2.2] at rhs
    have upper := child.2.2.2.2
    rw [← shape.2.1,shape.2.2] at upper
    exact summary_join child.2.2.2.1 upper lhs rhs⟩,#[],refs)

def readEntry (stmt : Stmt) (rail : Bool) (nonempty : emptyBox stmt rail = false)
    (active : Array Bool) (cached : active = stmt.pts.map (admissible stmt rail))
    (nodes : Array (WitnessE stmt rail)) : Parse (WitnessE stmt rail × List Nat) := do
  let op ← token
  let mask ← hexBits 16
  let width := stmt.words.size
  requireP (0 < mask && mask < 2^width) "mask"
  let lo := stmt.axes[0]!.full.a + (← num)
  let hi := lo + (← num)
  let ⟨span⟩ ← ensure (legal stmt rail lo hi = true) "span"
  have ordered : lo ≤ hi := of_decide_eq_true (Bool.and_eq_true_iff.mp span).2
  let src ← num
  let dst ← num
  let count ← num
  let mut ports := #[]
  for _ in [:2*width+2] do ports := ports.push (← num)
  let (node,links,refs) ← certifyE stmt rail nonempty active cached nodes op mask lo hi src dst ordered
  requireP (count == node.e.part.closed && ports == node.e.part.ports) "summary"
  expect links.size "edges"
  for (source,target) in links do
    expect source "source"
    expect target "target"
  return (node,refs)

def railE (s : Stmt) (o : Bool) : Parse {r // Correct (fullGraph s o) r} := do
  expect s.words.size "width"
  let root ← num
  let n ← num
  requireP (n ≥ 0 && n ≤ 10000000 && root == n-1) "header"
  if n == 0 then
    let ⟨e⟩ ← ensure (emptyBox s o = true) "empty"
    expect 0 "count"
    expect 0 "same"
    return ⟨(0,false),empty_correct s o e⟩
  let ⟨ne⟩ ← ensure (emptyBox s o = false) "nonempty"
  let mut nodes := #[]
  let mut used := #[]
  let active := s.pts.map (admissible s o)
  for _ in [:n.toNat] do
    let (node,refs) ← readEntry s o ne active rfl nodes
    nodes := nodes.push node
    for idx in refs do used := used.set! idx true
    used := used.push false
  requireP (used.pop.all id) "dead"
  let some w := nodes.back? | throw "root"
  let y := spanY s o
  let ⟨t⟩ ← ensure (w.e.l = y.a ∧ w.e.h = y.b ∧ w.e.mask = 2^s.words.size-1) "root"
  let ans := answer s.words.size w.e.part
  expect ans.1 "count"
  expect ans.2.toNat "same"
  return ⟨ans,by
    obtain ⟨frame,valid,eq⟩ := summary_finish w.valid
    rw [t.1,t.2.1,t.2.2,full_mask] at valid
    unfold ans
    rw [eq]
    exact root_correct s o ne frame valid⟩

def CorrectE (s : Stmt) (r : Result) :=
  Correct (fullGraph s false) (r.totalComponents,r.sameTotal) ∧
  Correct (fullGraph s true) (r.openComponents,r.sameOpen)
def bodyE (s : Stmt) : Parse {r // CorrectE s r} := do
  let a ← railE s false
  let b ← railE s true
  return ⟨⟨a.val.1,b.val.1,a.val.2,b.val.2⟩,a.property,b.property⟩
def BoundE (stmt dag : String) (r : Result) :=
  dag.startsWith (digest stmt ++ "\n" ++ stmt) = true ∧
  ∃ s, parseAll statement stmt = .ok s ∧ CorrectE s r

def canonicalEndD (text : String) : Bool :=
  let body := if text.endsWith "\r\n" then text.dropEnd 2 else
    if text.endsWith "\n" then text.dropEnd 1 else text.toSlice
  body.back?.any Char.isDigit

def verifyE (stmt dag : String) : Except String {r // BoundE stmt dag r} := do
  unless canonicalEndD dag do throw "trailing padding"
  let fields := (stmt.splitToList Char.isWhitespace).filter (· != "")
  unless String.intercalate " " fields ++ "\n" == stmt do throw "canonical statement"
  let pre := digest stmt ++ "\n" ++ stmt
  if bind : dag.startsWith pre then
    match e : parseAll statement stmt with
    | .error msg => throw msg
    | .ok s =>
      let r ← parseAll (bodyE s) (dag.drop pre.length).toString
      return ⟨r.val,bind,s,e,r.property⟩
  else throw "binding"

def checkDAGPure (stmt dag : String) : Except String Result :=
  (verifyE stmt dag).map Subtype.val

theorem checkerE_bound {stmt dag : String} {r : Result}
    (ok : checkDAGPure stmt dag = .ok r) : BoundE stmt dag r := by
  unfold checkDAGPure at ok
  cases e : verifyE stmt dag with
  | error msg => rw [e] at ok; contradiction
  | ok v => rw [e] at ok; cases ok; exact v.property

theorem dag_block_soundness {stmt dag : String} {r : Result}
    (ok : checkDAGPure stmt dag = .ok r) :
    ∃ s, parseAll statement stmt = .ok s ∧
      Count (Plain (fullGraph s false)) r.totalComponents ∧
      Count (Plain (fullGraph s true)) r.openComponents ∧
      (r.sameTotal = true ↔ Query (fullGraph s false)) ∧
      (r.sameOpen = true ↔ Query (fullGraph s true)) := by
  obtain ⟨_,s,p,x,y⟩ := checkerE_bound ok
  have u := world_markers s false
  have v := world_markers s true
  exact ⟨s,p,markers_count u x.1,markers_count v y.1,x.2.trans (markers_same u),y.2.trans (markers_same v)⟩
end RN
