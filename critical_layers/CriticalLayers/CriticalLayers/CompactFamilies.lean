import CriticalLayers.Compact

/-! Two smaller variants. Preserve the absolute physical coordinates,
all count functions and the actual solver. The harmonic one preserves
the entire unlabeled filtration by a single coordinate permutation. -/
open Lean.Grind Std RN Unified
namespace CriticalLayers
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
variable {d : Nat}
open Wiring Margin
namespace Station
variable {P Q J : Type} [DecidableEq P] [DecidableEq Q] [DecidableEq J]
variable {n m d : Nat} {f : P → Q} {G : Net (P ⊕ Q) J} {r : K}

namespace Capacity

theorem harmonic (complete : CompleteD K) (n : Nat) (hn : 2 ≤ n) :
    ∃ lo hi pins port construct, ∃ c : VecD K (size n+1+1) → K,
      Realization n (size n) (size n*size n) lo hi pins port construct c ∧
      ∀ a b, SameTower K (construct a) (construct b) := by
  let z : Fin n := ⟨0,by omega⟩
  have onto (a : Partition n) (y : Fin n) : ∃ x, assign a.label x = y := by
    exact ⟨(relocate a.label).inv (designated y),
      congrArg Sigma.fst ((relocate a.label).right (designated y))⟩
  obtain ⟨lo,hi,pins,port,c,h⟩ := Clique.family complete (seats n) z designated designated_inj
    (fun a => assign a.label) onto (fun a i j => (assigned_iff _ _ _).trans (a.label_iff i j))
  exact ⟨lo,hi,pins,port,_,c,h,fun a b =>
    ⟨_,(Clique.rename _ _ _ _ (move_ok a.label b.label)).all_tracks (Clique.layout (seats n))⟩⟩

/-- The first class is forced to use colour zero. The other n-1
colours have a permanent representative each. -/
def pad (f : Fin (n+1) → Fin (n+1)) : Fin (n+1) ⊕ Fin n → Fin (n+1)
  | .inl i => (Perm.exchange (f 0) 0).toFun (f i)
  | .inr j => j.succ

theorem pad_onto (f : Fin (n+1) → Fin (n+1)) (y : Fin (n+1)) : ∃ x, pad f x = y := by
  cases y using Fin.cases with
  | zero => exact ⟨.inl 0,Perm.exchange_first ..⟩
  | succ j => exact ⟨.inr j,rfl⟩

theorem linear (complete : CompleteD K) (k : Nat) :
    let N := (k+1)+k
    ∃ lo hi pins port construct, ∃ c : VecD K (N+1+1) → K,
      Realization (k+1) N (N*N) lo hi pins port construct c := by
  let A := (Deck.fin (k+1)).sum (Deck.fin k)
  obtain ⟨lo,hi,pins,port,c,h⟩ := Clique.family complete A 0 Sum.inl
    (fun _ _ e => Sum.inl.inj e) (fun a => pad a.label) (fun a => pad_onto _)
    (fun a i j => ((Perm.exchange (a.label 0) 0).inj_iff _ _).trans (a.label_iff i j))
  exact ⟨lo,hi,pins,port,_,c,h⟩

omit [DecidableEq P] in
/-- Already the all-together instance forces this many positions
when at least n groups are represented and labels cannot coincide. -/
theorem linear_lower (k : Nat) (A : Deck P m) (label : Fin (k+1) → P)
    (inj : ∀ i j, label i = label j → i=j)
    (f : P → Fin (k+1)) (onto : ∀ y, ∃ x, f x = y)
    (one : ∀ i, f (label i) = f (label 0)) : (k+1)+k ≤ m := by
  let σ := Perm.exchange 0 (f (label 0))
  let s := fun i : Fin k => Classical.choose (onto (σ.toFun i.succ))
  have colour (i) : f (s i) = σ.toFun i.succ := Classical.choose_spec (onto _)
  have tag (i) : f (label i) = σ.toFun 0 := (one i).trans (Perm.exchange_first ..).symm
  have sep (i j) : label i ≠ s j := by
    intro e
    have eq := tag i
    rw [e,colour] at eq
    exact Fin.succ_ne_zero j (σ.inj eq)
  let e := Sum.elim label s
  have unique : ∀ i j, e i = e j → i=j := by
    rintro (i|i) (j|j) eq
    · exact congrArg Sum.inl (inj _ _ eq)
    · exact False.elim (sep i j eq)
    · exact False.elim (sep j i eq.symm)
    have v : f (s i) = f (s j) := congrArg f eq
    rw [colour,colour] at v
    exact congrArg Sum.inr (Fin.succ_inj.mp (σ.inj v))
  let B := (Deck.fin (k+1)).sum (Deck.fin k)
  have bound := (nodup_image B.once unique).length_le_of_subset (l₂:=A.all)
    (fun {_} _ => A.full _)
  rwa [List.length_map,B.size,A.size] at bound

end Capacity
end Station
end CriticalLayers
