import CriticalLayers.Binary32Gates

/-! Explicit indexing of one shared anchor, n station axes and m gate
axes. Enumerations are complete and duplicate-free, with inverse codecs. -/
open Lean.Grind Std RN Unified
namespace CriticalLayers
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
variable {d : Nat}
open Wiring
namespace Station

variable {V J U : Type} {n m : Nat}

structure Deck (V : Type) (n : Nat) where
  all : List V
  full : ∀ i, i ∈ all
  once : all.Nodup
  size : all.length = n

def Deck.fin (n : Nat) : Deck (Fin n) n :=
  ⟨List.finRange n,List.mem_finRange,List.nodup_finRange n,by simp⟩

theorem nodup_image {xs : List V} (h : xs.Nodup) {f : V → J}
    (inj : ∀ x y, f x = f y → x = y) : (xs.map f).Nodup :=
  List.pairwise_map.mpr (h.imp fun {x y} ne eq => ne (inj x y eq))

def Deck.sum (A : Deck V n) (B : Deck J m) : Deck (V ⊕ J) (n+m) where
  all := A.all.map Sum.inl ++ B.all.map Sum.inr
  full := by intro i; cases i <;> simp [A.full,B.full]
  once := by
    apply List.nodup_append.mpr
    refine ⟨nodup_image A.once (by grind),nodup_image B.once (by grind),?_⟩
    simp
  size := by simp [A.size,B.size]

def pairs (xs : List V) (ys : List J) := xs.flatMap fun i => ys.map fun j => (i,j)

theorem mem_pairs {xs : List V} {ys : List J} {i : V} {j : J} :
    (i,j) ∈ pairs xs ys ↔ i ∈ xs ∧ j ∈ ys := by simp [pairs]

theorem pairs_length (xs : List V) (ys : List J) :
    (pairs xs ys).length = xs.length * ys.length := by
  induction xs with
  | nil => simp [pairs]
  | cons a l ih =>
    unfold pairs at *
    simp [ih,Nat.add_mul,Nat.add_comm]

theorem pairs_once {xs : List V} {ys : List J} (a : xs.Nodup) (b : ys.Nodup) :
    (pairs xs ys).Nodup := by
  apply List.pairwise_flatMap.mpr
  refine ⟨fun _ _ => nodup_image b (by grind),a.imp ?_⟩
  intro i j neq x hx y hy eq
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
  exact neq (Prod.mk.inj eq).1

def Deck.prod (A : Deck V n) (B : Deck J m) : Deck (V × J) (n*m) where
  all := pairs A.all B.all
  full := fun p => mem_pairs.mpr ⟨A.full p.1,B.full p.2⟩
  once := pairs_once A.once B.once
  size := by rw [pairs_length,A.size,B.size]

def Deck.decode (A : Deck V n) (i : Fin n) : V := A.all[i.val]'(by rw [A.size]; exact i.isLt)

def Deck.encode [DecidableEq V] (A : Deck V n) (v : V) : Fin n :=
  ⟨A.all.idxOf v,by have := List.idxOf_lt_length_iff.mpr (A.full v); have := A.size; omega⟩

@[simp] theorem Deck.decode_encode [DecidableEq V] (A : Deck V n) (v : V) :
    A.decode (A.encode v) = v := List.getElem_idxOf _

@[simp] theorem Deck.encode_decode [DecidableEq V] (A : Deck V n) (i : Fin n) :
    A.encode (A.decode i) = i := Fin.ext (A.once.idxOf_getElem _ _)

theorem Deck.inj [DecidableEq V] (A : Deck V n) {i j : V} (e : A.encode i = A.encode j) :
    i = j := by simpa using congrArg A.decode e

structure Layout (V J : Type) (n m : Nat) where
  stations : Deck V n
  ports : Deck J m

namespace Layout
variable (L : Layout V J n m)
def axes := L.stations.sum L.ports
def pack (a : U) (f : V → U) (g : J → U) : VecD U (n+m+1) :=
  Fin.cases a (fun i => Sum.elim f g (L.axes.decode i))

variable [DecidableEq V] [DecidableEq J]
def X (i : V) : Fin (n+m+1) := (L.axes.encode (.inl i)).succ
def Y (j : J) : Fin (n+m+1) := (L.axes.encode (.inr j)).succ

omit [DecidableEq V] [DecidableEq J] in
@[simp] theorem at_anchor (a : U) (f : V → U) (g : J → U) : L.pack a f g 0 = a := rfl

@[simp] theorem at_x (a : U) (f : V → U) (g : J → U) (i : V) : L.pack a f g (L.X i) = f i := by
  simp [X,pack]
@[simp] theorem at_y (a : U) (f : V → U) (g : J → U) (j : J) : L.pack a f g (L.Y j) = g j := by
  simp [Y,pack]

theorem x_inj {i j : V} (h : L.X i = L.X j) : i = j :=
  Sum.inl.inj (L.axes.inj (Fin.succ_inj.mp h))
theorem y_inj {i j : J} (h : L.Y i = L.Y j) : i = j :=
  Sum.inr.inj (L.axes.inj (Fin.succ_inj.mp h))
theorem disjoint (i : V) (j : J) : L.X i ≠ L.Y j := by
  intro h
  have := L.axes.inj (Fin.succ_inj.mp h)
  contradiction

theorem split (k : Fin (n+m+1)) :
    k = 0 ∨ (∃ i, k = L.X i) ∨ (∃ j, k = L.Y j) := by
  cases k using Fin.cases with
  | zero => exact .inl rfl
  | succ i =>
    have h := L.axes.encode_decode i
    cases e : L.axes.decode i with
    | inl v =>
      rw [e] at h
      exact .inr (.inl ⟨v,congrArg Fin.succ h.symm⟩)
    | inr w =>
      rw [e] at h
      exact .inr (.inr ⟨w,congrArg Fin.succ h.symm⟩)

theorem coords {P : Fin (n+m+1) → Prop} (a : P 0) (x : ∀ i, P (L.X i))
    (y : ∀ j, P (L.Y j)) : ∀ i, P i := by
  intro k
  rcases L.split k with rfl|⟨i,rfl⟩|⟨j,rfl⟩
  · exact a
  · exact x i
  exact y j

theorem ext {x y : VecD U (n+m+1)} (a : x 0 = y 0)
    (f : ∀ i, x (L.X i) = y (L.X i)) (g : ∀ j, x (L.Y j) = y (L.Y j)) : x = y :=
  funext (L.coords a f g)

end Layout
end Station
end CriticalLayers
