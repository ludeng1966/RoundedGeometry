import CriticalLayers.SolverHeights

/-! Executable finite encoder. A successful pair contributes an edge
at its own exact rational height only. The last pass assigns
each class its least label, making the code determined by a partition. -/
open Lean.Grind Std RN Unified
namespace CriticalLayers
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
variable {d : Nat}
open Unified.Filtration
variable {S T U : VecD K d → Prop} {W : CutsD K d} {p q x y : VecD K d}
variable {a b r s t u v e : K} {c : VecD K d → K}
open Station
namespace FiltrationCode
namespace Solver
variable {n : Nat} {i j k : Fin n}

def least (i : Fin n) (test : Fin n → Bool) :=
  ((List.finRange n).filter test).min?.getD i

theorem least_eq (P : Partition n) (i : Fin n) (test : Fin n → Bool)
    (ok : ∀ j, test j = true ↔ P.rel i j) : least i test = first P i := by
  have mem (j) : j ∈ (List.finRange n).filter test ↔ P.rel i j := by simp [ok]
  have m : ((List.finRange n).filter test).min? = some (first P i) :=
    List.min?_eq_some_iff.mpr ⟨(mem _).mpr (first_mem _ _),
      fun _ h => first_le _ ((mem _).mp h)⟩
  unfold least
  rw [m]
  rfl

def child (H : Heights n) (u : Rat) (i : Fin n) :=
  least i (fun j => decide (i=j ∨ u < H i j))

def edge (T : Table n) (a : Fin n × Fin n) :=
  let r := value (T a.1 a.2)
  (child (heights T) r a.1,child (heights T) r a.2)

def links (T : Table n) :=
  ((pairs (List.finRange n) (List.finRange n)).filter
    (fun a => hit (T a.1 a.2))).map (edge T)

/-- A concrete length-indexed vector is stored after each merge. -/
def buckets : List (Fin n × Fin n) → Vector (Fin n) n
  | [] => Vector.ofFn id
  | (u,v)::es =>
    let r := buckets es
    Vector.ofFn (fun i => if r[i.val] = r[v.val] then r[u.val] else r[i.val])

def joinLabels (es : List (Fin n × Fin n)) (i : Fin n) := (buckets es)[i.val]

theorem nil_join (i : Fin n) : joinLabels [] i = i := by
  simp [joinLabels,buckets]

theorem next_join (u v i : Fin n) (es : List (Fin n × Fin n)) :
    joinLabels ((u,v)::es) i =
      if joinLabels es i = joinLabels es v then joinLabels es u else joinLabels es i := by
  simp [joinLabels,buckets]
  rfl

theorem joins {es : List (Fin n × Fin n)} (e : (i,j) ∈ es) :
    joinLabels es i = joinLabels es j := by
  induction es with
  | nil => contradiction
  | cons a l ih =>
    obtain ⟨u,v⟩ := a
    simp only [next_join]
    rcases List.mem_cons.mp e with m|m
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj m
      simp
    rw [ih m]

theorem no_extra {es : List (Fin n × Fin n)} (P : Partition n)
    (e : ∀ a ∈ es, P.rel a.1 a.2)
    (same : joinLabels es i = joinLabels es j) : P.rel i j := by
  induction es generalizing i j with
  | nil =>
    simp only [nil_join] at same
    subst j; exact P.laws.refl i
  | cons a l ih =>
    obtain ⟨u,v⟩ := a
    have r : P.rel u v := e _ (List.mem_cons_self ..)
    have sub (x y) := ih (i:=x) (j:=y) (fun b m => e b (List.mem_cons_of_mem _ m))
    simp only [next_join] at same
    by_cases a : joinLabels l i = joinLabels l v
    · by_cases b : joinLabels l j = joinLabels l v
      · exact sub i j (a.trans b.symm)
      have c : joinLabels l u = joinLabels l j := by simpa [a,b] using same
      exact P.laws.trans (sub i v a) (P.laws.trans (P.laws.symm r) (sub u j c))
    by_cases b : joinLabels l j = joinLabels l v
    · have c : joinLabels l i = joinLabels l u := by simpa [a,b] using same
      exact P.laws.trans (sub i u c) (P.laws.trans r (P.laws.symm (sub j v b)))
    exact sub i j (by simpa [a,b] using same)

structure Packet (n : Nat) where
  labels : Fin n → Fin n
  flags : Fin n → Bool

def encode (T : Table n) : Packet n :=
  let g := buckets (links T)
  ⟨fun i => least i (fun j => decide (g[i.val] = g[j.val])),fun i => hit (T i i)⟩

def bit (H : Heights n) (m : Packet n) (i j : Fin n) :=
  if i=j then m.flags i else decide
    (m.labels (child H (H i j) i) = m.labels (child H (H i j) j))

def decode (H : Heights n) (m : Packet n) : Table n :=
  fun i j => restore (H i j) (bit H m i j)

theorem event {T : Table n} (m : hit (T i j) = true) : edge T (i,j) ∈ links T :=
  List.mem_map.mpr ⟨(i,j),List.mem_filter.mpr
    ⟨mem_pairs.mpr ⟨List.mem_finRange _,List.mem_finRange _⟩,m⟩,rfl⟩

end Solver
end FiltrationCode
end CriticalLayers
