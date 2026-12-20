import Unified.PromiseQTruth

/-! Concrete prefix notation for fully nested QBF. Every node begins
with three bits. The reference payload uses the same binary code as
the normalized source. The parser is total on all finite strings. -/
open Wiring
namespace Unified
namespace Rails
namespace Endpoint
namespace Q
open Source

open Bits

def writeTree : Tree → Stream
  | .bit b => [false,false,b]
  | .ref j => [false,true,false] ++ binary.put j
  | .neg t => [false,true,true] ++ writeTree t
  | .join c l r => [true,false,c] ++ writeTree l ++ writeTree r
  | .quant u t => [true,true,u] ++ writeTree t

def getTree : Nat → Stream → Option (Tree × Stream)
  | _+1, false::false::b::s => some (.bit b,s)
  | _+1, false::true::false::s => do
    let (j,r) ← binary.get s
    return (.ref j,r)
  | n+1, false::true::true::s => do
    let (t,r) ← getTree n s
    return (.neg t,r)
  | n+1, true::false::c::s => do
    let (l,s') ← getTree n s
    let (r,u) ← getTree n s'
    return (.join c l r,u)
  | n+1, true::true::b::s => do
    let (t,r) ← getTree n s
    return (.quant b t,r)
  | _, _ => none

theorem write_cost (t : Tree) : 3*size t ≤ (writeTree t).length := by
  induction t <;> simp only [size,writeTree,List.length_append,List.length_cons,
    List.length_nil] <;> omega

theorem read_tree (t : Tree) (s : Stream) (n : Nat) (u : size t ≤ n) :
    getTree n (writeTree t ++ s) = some (t,s) := by
  induction t generalizing n s with
  | bit =>
    rw [size] at u
    cases n
    · omega
    rfl
  | ref j =>
    rw [size] at u
    cases n
    · omega
    simp [writeTree,getTree,binary.inverse]
  | neg t ih =>
    rw [size] at u
    cases n with
    | zero => omega
    | succ n =>
      simp [writeTree,getTree,ih s n (by omega)]
  | join c l r ih jh =>
    rw [size] at u
    cases n with
    | zero => omega
    | succ n =>
      simp [writeTree,getTree,ih (writeTree r ++ s) n (by omega), jh s n (by omega)]
  | quant b t ih =>
    rw [size] at u
    cases n with
    | zero => omega
    | succ n =>
      simp [writeTree,getTree,ih s n (by omega)]

def parseTree (s : Stream) : Option Tree := do
  let (t,[]) ← getTree s.length s | none
  if scopeOK 0 t ∧ writeTree t = s then some t else none

theorem parse_tree {s : Stream} {t : Tree} :
    parseTree s = some t ↔ scopeOK 0 t = true ∧ writeTree t = s := by
  constructor
  · intro g
    unfold parseTree at g
    cases h : getTree s.length s with
    | none => simp [h] at g
    | some q =>
      obtain ⟨r,w⟩ := q
      cases w with
      | cons => simp [h] at g
      | nil =>
        rw [h] at g
        change (if scopeOK 0 r ∧ writeTree r=s then some r else none) = some t at g
        split at g
        · cases Option.some.inj g; assumption
        contradiction
  rintro ⟨ok,rfl⟩
  have u := read_tree t [] (writeTree t).length (by have := write_cost t; omega)
  rw [List.append_nil] at u
  simp [parseTree,u,ok]

def AcceptTree (s : Stream) :=
  ∃ t : Tree, writeTree t = s ∧ scopeOK 0 t = true ∧ valid t

theorem tree_semantics (s : Stream) :
    AcceptTree s ↔ ∃ t, parseTree s = some t ∧ valid t := by
  simp only [AcceptTree,parse_tree,and_assoc]
  exact exists_congr fun _ => and_left_comm

end Q


end Endpoint
end Rails
end Unified
