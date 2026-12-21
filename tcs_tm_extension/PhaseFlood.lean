import PhaseStorage

/-! An instrumented version of the exact layer search. The work
coordinate counts a full scan for each list membership, including
short-circuited entries. The live frontier starts with one extra seed.
We charge both filters on every attempted layer. -/
namespace Wiring.Phase.Slices.Meter
open RN.Flood
variable {X R : Type} [DecidableEq X] [DecidableEq R]

def probe (T : List (X × X)) := 2*(T.length+1)+1

def sweep (T : List (X × X)) : Nat → List X → List X → List X × Nat
  | 0, seen, _ => (seen,1)
  | n+1, seen, todo =>
    let P := neighbour (arc T) seen
    let fresh := todo.filter P
    let scans := 1 + 2*(todo.length+1)*(seen.length+1)*probe T
    if fresh.isEmpty then (seen,scans)
    else
      let child := sweep T n (fresh++seen) (todo.filter fun x => !P x)
      (child.1,scans+child.2)

theorem sweep_exact (T : List (X × X)) (n : Nat) (L Q : List X) :
    (sweep T n L Q).1 = visit (arc T) n L Q := by
  induction n generalizing L Q with
  | zero => rfl
  | succ n ih =>
    rw [sweep,visit]; dsimp only; split
    · rfl
    exact ih _ _

omit [DecidableEq X] in
theorem partition_size (L : List X) (p : X → Bool) :
    (L.filter p).length + (L.filter fun x => !p x).length = L.length := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    cases e : p x <;> simp [e] <;> omega

def waveMax (v t : Nat) := 1 + 2*(v+2)*(v+2)*(2*(t+1)+1)

theorem sweep_bound (T : List (X × X)) {n v t : Nat} {L Q : List X}
    (size : L.length+Q.length ≤ v+1) (rel : T.length ≤ t) :
    (sweep T n L Q).1.length ≤ v+1 ∧ (sweep T n L Q).2 ≤ 1+n*waveMax v t := by
  induction n generalizing L Q with
  | zero => simp [sweep]; omega
  | succ n ih =>
    let p := neighbour (arc T) L
    have a := partition_size Q p
    have b := ih (L:=(Q.filter p)++L) (Q:=Q.filter fun x => !p x)
      (by rw [List.length_append]; omega)
    have m : 1+2*(Q.length+1)*(L.length+1)*probe T ≤ waveMax v t := by
      unfold waveMax probe
      exact Nat.add_le_add_left (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega)) (by omega)) _
    rw [sweep,Nat.succ_mul n]
    dsimp only; split
    · simp only; omega
    simp only; unfold p at b; omega

def row (T : List (X × X)) (L : List X) (x : X) :=
  let done := sweep T L.length [x] L
  let cells := (L.filter fun y => decide (y ∈ done.1)).map fun y => (x,y)
  (cells,done.2+(L.length+1)*(done.1.length+2))

def collect {U V : Type} (f : U → List V × Nat) : List U → List V × Nat
  | [] => ([],0)
  | a::l =>
    let p := f a
    let q := collect f l
    (p.1++q.1,p.2+q.2)

theorem collect_exact {U V : Type} (f : U → List V × Nat) (l : List U) :
    (collect f l).1 = l.flatMap fun a => (f a).1 := by
  induction l <;> simp_all [collect]

theorem collect_bound {U V : Type} (f : U → List V × Nat) (l : List U)
    {b : Nat} (h : ∀ u, (f u).2 ≤ b) : (collect f l).2 ≤ l.length*b := by
  induction l with
  | nil => simp [collect]
  | cons u l ih =>
    simp only [collect,List.length_cons,Nat.succ_mul]
    have := h u; omega

def rowMax (v t : Nat) := 1+v*waveMax v t+(v+1)*(v+3)
def closeMax (v t : Nat) := 1+(v+1)*(t+1)+v*rowMax v t

def close (L : List X) (T : List (X × X)) :=
  let live := active L T
  let rows := collect (row T live) live
  (rows.1,1+(L.length+1)*(T.length+1)+rows.2)

theorem close_exact (L : List X) (T : List (X × X)) :
    (close L T).1 = saturate L T := by
  simp only [close,collect_exact,row,sweep_exact,saturate,search]
  rfl

theorem close_bound {L : List X} {T : List (X × X)} {v t : Nat}
    (lv : L.length ≤ v) (lt : T.length ≤ t) :
    (close L T).2 ≤ closeMax v t := by
  let A := active L T
  have a : A.length ≤ v := Nat.le_trans (List.length_filter_le _ _) lv
  have h (x : X) : (row T A x).2 ≤ rowMax v t := by
    have b := sweep_bound (n:=A.length) (L:=[x]) (Q:=A) (v:=v) T (by simp; omega) lt
    exact Nat.add_le_add
      (Nat.le_trans b.2 (Nat.add_le_add_left (Nat.mul_le_mul_right _ a) _))
      (Nat.mul_le_mul (by omega) (by omega))
  exact Nat.add_le_add
    (Nat.add_le_add_left (Nat.mul_le_mul (Nat.succ_le_succ lv) (Nat.succ_le_succ lt)) _)
    (Nat.le_trans (collect_bound _ A h) (Nat.mul_le_mul_right _ a))

end Wiring.Phase.Slices.Meter
