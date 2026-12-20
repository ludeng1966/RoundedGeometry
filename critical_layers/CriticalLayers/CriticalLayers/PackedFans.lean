import CriticalLayers.OptimalPacking

/-! Retain the original complete bipartite architecture while using
the minimum fixed capacities on the left. -/
open Lean.Grind Std RN Unified
namespace CriticalLayers
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
variable {d : Nat}
open Wiring Margin
namespace Station
variable {P Q J : Type} [DecidableEq P] [DecidableEq Q] [DecidableEq J]
variable {n m d : Nat} {f : P → Q} {G : Net (P ⊕ Q) J} {r : K}

namespace Capacity

def move (f g : Fin n → Fin n) := (relocate g).symm.comp (relocate f)

theorem move_ok (f g : Fin n → Fin n) (x : Seat n) :
    assign g ((move f g).toFun x) = assign f x :=
  congrArg Sigma.fst ((relocate g).right ((relocate f).toFun x))

theorem packed_rename (f g : Fin n → Fin n) :
    Rename (floorNet (seats n) (Deck.fin n) (assign f))
      (floorNet (seats n) (Deck.fin n) (assign g)) ((move f g).onLeft (Fin n)) :=
  floor_rename _ _ _ _ _ (move_ok f g)

theorem packed_fans (complete : CompleteD K) (n : Nat) (hn : 2 ≤ n) :
    ∃ lo hi pins port construct, ∃ c : VecD K (size n+n+1+1) → K,
      Realization n (size n+n) (size n+n+2*(size n*n)) lo hi pins port construct c ∧
      ∀ a b, SameTower K (construct a) (construct b) := by
  let z : Fin n := ⟨0,by omega⟩
  obtain ⟨c,h⟩ := family_spec complete (seats n) z designated designated_inj
    (fun a => assign a.label) (fun a i j => (assigned_iff _ _ _).trans (a.label_iff i j))
  exact ⟨_,_,_,_,_,c,h,fun a b =>
    ⟨_,(packed_rename a.label b.label).all_tracks (floorLayout (seats n) (Deck.fin n))⟩⟩

end Capacity
end Station
end CriticalLayers
