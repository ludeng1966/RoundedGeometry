import NodeTable

/-! Effects of appending gates, with a bound on the number written
and preservation of the meanings of all earlier addresses. -/
namespace Wiring.Phase.Slices.Graph
open DAG
variable {α β : Type} {N k l a b j i : Nat}
variable {T U V : Table} {d : Node} {r : Root} {x y : β} {m : Algebra β}

structure Grows (m : Algebra β) (N k : Nat) (T U : Table) : Prop where
  before : T.size ≤ U.size
  size : U.size ≤ T.size+k
  wired : Wired N U
  stable : ∀ i, i≤T.size → peek m U i = peek m T i

structure Writes (m : Algebra β) (N k : Nat) (T : Table) (r : Root) (x : β) : Prop where
  grows : Grows m N k T r.code
  bound : r.addr ≤ r.code.size
  result : peek m r.code r.addr = x

theorem Grows.thenDo (h : Grows m N k T U) (g : Grows m N l U V) :
    Grows m N (k+l) T V := by
  have b := h.size
  have v := g.size
  exact ⟨Nat.le_trans h.before g.before,by omega,g.wired,fun i a =>
    (g.stable i (Nat.le_trans a h.before)).trans (h.stable i a)⟩

theorem Writes.prepend (h : Writes m N l U r x) (q : Grows m N k T U) :
    Writes m N (k+l) T r x :=
  ⟨q.thenDo h.grows,h.bound,h.result⟩

theorem Writes.relax (h : Writes m N k T r x) (a : k≤l) : Writes m N l T r x :=
  ⟨⟨h.grows.before,Nat.le_trans h.grows.size (Nat.add_le_add_left a _),
    h.grows.wired,h.grows.stable⟩,h.bound,h.result⟩

def skip (T : Table) : Root := ⟨T,0⟩
def append (T : Table) (d : Node) : Root := ⟨T.push d,T.size+1⟩

theorem null (m : Algebra β) (w : Wired N T) (k : Nat) : Writes m N k T (skip T) m.zero :=
  ⟨⟨Nat.le_refl _,Nat.le_add_right ..,w,fun _ _ => rfl⟩,Nat.zero_le _,zero m T⟩

theorem one (m : Algebra β) (w : Wired N T) (v : Node.Safe N T.size d) :
    Writes m N 1 T (append T d) (d.eval m (values m T)) := by
  unfold append
  refine ⟨⟨?_,?_,wired_push w v,fun i h => earlier _ _ h⟩,?_,last m T d⟩ <;> simp

theorem combine (w : Wired N T) (p : a≤T.size) (q : b≤T.size)
    (l : peek m T a=x) (h : peek m T b=y) :
    Writes m N 1 T (append T (.combine a b)) (m.join x y) := by
  rw [← l,← h]
  exact one m w (d:=.combine a b) ⟨p,q⟩

theorem Writes.double (h : Writes m N k T r x) :
    Writes m N (k+1) T (append r.code (.combine r.addr r.addr)) (m.join x x) :=
  (combine h.grows.wired h.bound h.bound h.result h.result).prepend h.grows

theorem Writes.addLeft (h : Writes m N k T r x) (v : a≤T.size) (e : peek m T a=y) :
    Writes m N (k+1) T (append r.code (.combine a r.addr)) (m.join y x) :=
  (combine h.grows.wired (Nat.le_trans v h.grows.before) h.bound
    ((h.grows.stable _ v).trans e) h.result).prepend h.grows

def powers (T : Table) (a : Nat) : Schedule → Root
  | .zero => skip T
  | .bit p b =>
    let r := powers T a p
    let u := append r.code (.combine r.addr r.addr)
    if b then append u.code (.combine a u.addr) else u

theorem powers_ok (w : Wired N T) (v : a≤T.size) (e : peek m T a=x) (c : Schedule) :
    Writes m N (rounds c) T (powers T a c) (power m.zero x m.join c) := by
  induction c with
  | zero => exact null m w _
  | bit p b ih =>
    cases b
    · exact ih.double
    exact ih.double.addLeft v e

end Wiring.Phase.Slices.Graph
