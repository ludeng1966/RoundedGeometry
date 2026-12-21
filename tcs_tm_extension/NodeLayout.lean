import NodeExtend

/-! Compile a shared plan once. A load uses a seam offset. The span
length is maintained arithmetically, without expanding repeated words.
A zero exponent does not touch the child. -/
namespace Wiring.Phase.Slices.Graph
open DAG
variable {α β : Type} {N k l a b j i : Nat}
variable {T U V : Table} {d : Node} {r : Root} {x y : β} {m : Algebra β}
variable {R : Type} [DecidableEq R] {rows : List R} {leaf : Nat → State R}

structure Layout where
  root : Root
  span : Nat
  deriving Repr, DecidableEq

def layout (T : Table) (j : Nat) : Plan α → Layout
  | .empty => ⟨skip T,0⟩
  | .seam _ => ⟨append T (.load j),1⟩
  | .join p q =>
    let t := layout T j p
    let u := layout t.root.code (j+t.span) q
    ⟨append u.root.code (.combine t.root.addr u.root.addr),t.span+u.span⟩
  | .share p c =>
    if factor c = 0 then ⟨skip T,0⟩
    else
      let t := layout T j p
      ⟨powers t.root.code t.root.addr c, factor c*t.span⟩

theorem layout_span (T : Table) (j : Nat) (P : Plan α) :
    (layout T j P).span=P.trace.length := by
  induction P generalizing T j with
  | empty | seam => rfl
  | join p q l r => simp only [layout,l,r,Plan.trace,List.length_append]
  | share p c ih =>
    rw [layout,Plan.trace,expansion,copy_size]
    split
    · simp [*]
    simp only [ih]

def summaries (rows : List R) (leaf : Nat → State R) : Algebra (Option (State R)) :=
  ⟨none,fun i => some (leaf i),chain rows⟩

theorem layout_ok (rows : List R) (leaf : Nat → State R) (P : Plan α)
    (w : Wired N T) (v : j+P.trace.length≤N) :
    Writes (summaries rows leaf) N P.cost T (layout T j P).root (byOffset rows leaf j P).2 := by
  induction P generalizing T j with
  | empty => exact null _ w _
  | seam x =>
    have b : j<N := by simp [Plan.trace] at v;omega
    exact one _ w (d:=.load j) b
  | join p q l r =>
    rw [Plan.trace,List.length_append] at v
    have b := l w (j:=j) (by omega)
    have c := r b.grows.wired (j:=j+p.trace.length) (by omega)
    have d := (c.addLeft b.bound b.result).prepend b.grows
    simp only [layout,layout_span,byOffset,Stack.by_len,Plan.cost,Nat.add_assoc]
    exact d
  | share p c ih =>
    rw [Plan.trace,expansion,copy_size] at v
    simp only [layout,byOffset]
    split
    · exact null _ w _
    rename_i e
    have a := Nat.le_mul_of_pos_left p.trace.length (show 0<factor c by omega)
    have b := ih w (j:=j) (by omega)
    exact (powers_ok b.grows.wired b.bound b.result c).prepend b.grows

theorem without_letters (T : Table) (j : Nat) (P : Plan α) :
    layout T j (Guards.Front.Cost.skeleton P)=layout T j P := by
  induction P generalizing T j <;> simp_all only [Guards.Front.Cost.skeleton,layout]

def build (P : Plan α) := (layout #[] 0 P).root

theorem build_ok (rows : List R) (leaf : Nat → State R) (P : Plan α) :
    (build P).Safe P.trace.length ∧ (build P).code.size ≤ P.cost ∧
    (build P).eval (summaries rows leaf) = (byOffset rows leaf 0 P).2 := by
  have a := layout_ok rows leaf P (T:=#[]) (N:=P.trace.length) (j:=0)
    (by intro i h;simp at h) (by simp)
  exact ⟨⟨a.grows.wired,a.bound⟩,by simpa [build] using a.grows.size,a.result⟩

end Wiring.Phase.Slices.Graph
