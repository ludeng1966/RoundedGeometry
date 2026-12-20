import CriticalLayers.Relabel

/-! Balanced fibers by a row-wise exchange. The same permutation works
for every radius and fixes the anchor, testing axis and right vertices. -/
open Lean.Grind Std RN Unified
namespace CriticalLayers
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
variable {d : Nat}
open Wiring Margin
namespace Station
variable {P Q J : Type} [DecidableEq P] [DecidableEq Q] [DecidableEq J]
variable {n m d : Nat} {f : P → Q} {G : Net (P ⊕ Q) J} {r : K}
open Quotients

omit [DecidableEq P] in
theorem floor_rename (A : Deck P n) (B : Deck Q m) (f g : P → Q) (σ : Perm P)
    (same : ∀ i, g (σ.toFun i) = f i) :
    Rename (floorNet A B f) (floorNet A B g) (σ.onLeft Q) := by
  refine ⟨rfl,rfl,?_,fun _ _ => rfl,?_⟩
  · intro i j
    rw [(floor_fans A B f).edges,(floor_fans A B g).edges]
    cases i <;> cases j <;> rfl
  intro i j
  change decide (colour g _ = colour g _) = decide (colour f i = colour f j)
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_iff,decide_eq_true_iff]
  cases i <;> cases j <;> simp [Perm.onLeft,colour,same]

def SameTower (K : Type) [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K]
    [Field K] [OrderedRing K] {s : Nat} (U V : Program s) :=
  ∃ σ : Perm (Fin s), ∀ (mode : Mode) (t : K),
    Matches (mode.track U.Region t) (mode.track V.Region t) (σ.act) (σ.symm.act)

def rows (z : Q) (f : P → Q) : Perm (P × Q) :=
  Perm.row P (fun i => Perm.exchange z (f i))

def balanced (z : Q) (f : P → Q) : P × Q → Q := fun x => ((rows z f).toFun x).2

omit [DecidableEq P] in
theorem marked_row (z : Q) (f : P → Q) (i : P) : balanced z f (i,z) = f i :=
  Perm.exchange_first z (f i)

def pairRows (z : Q) (f g : P → Q) : Perm (P × Q) := (rows z g).symm.comp (rows z f)

omit [DecidableEq P] in
theorem pairRows_ok (z : Q) (f g : P → Q) (x) :
    balanced z g ((pairRows z f g).toFun x) = balanced z f x := by
  change ((rows z g).toFun ((rows z g).inv ((rows z f).toFun x))).2 = _
  rw [(rows z g).right]
  rfl

omit [DecidableEq P] in
theorem balanced_rename (A : Deck P n) (B : Deck Q m) (z : Q) (f g : P → Q) :
    Rename (floorNet (A.prod B) B (balanced z f)) (floorNet (A.prod B) B (balanced z g))
      ((pairRows z f g).onLeft Q) :=
  floor_rename _ _ _ _ _ (pairRows_ok z f g)

theorem balanced_isometry (K : Type) [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K]
    [Field K] [OrderedRing K] (A : Deck P n) (B : Deck Q m) (z : Q) (f g : P → Q) :
    SameTower K (floorProgram (A.prod B) B (balanced z f))
      (floorProgram (A.prod B) B (balanced z g)) :=
  ⟨_,(balanced_rename A B z f g).all_tracks (floorLayout (A.prod B) B)⟩

theorem balanced_fixes (A : Deck P n) (B : Deck Q m) (z : Q) (f g : P → Q) (j : Q) :
    let L := floorLayout (A.prod B) B
    let σ := L.axesPerm ((pairRows z f g).onLeft Q)
    σ.toFun 0 = 0 ∧ σ.toFun (L.Y 0) = L.Y 0 ∧ σ.toFun (L.X (.inr j)) = L.X (.inr j) ∧
    σ.act (probe L (floorNet (A.prod B) B (balanced z f)) (.inr j)) =
      probe L (floorNet (A.prod B) B (balanced z g)) (.inr j) :=
  ⟨rfl,Layout.y_map ..,Layout.x_map ..,(balanced_rename A B z f g).probes _ (.inr j)⟩

noncomputable def expanded (z : Fin n) := family ((Deck.fin n).prod (Deck.fin n))
  (fun a : Partition n => balanced z a.label)

theorem balanced_realization (complete : CompleteD K) (n : Nat) (hn : 2 ≤ n) :
    ∃ lo hi pins port construct, ∃ c : VecD K (n*n+n+1+1) → K,
      Realization n (n*n+n) (n*n+n+2*(n*n*n)) lo hi pins port construct c ∧
      ∀ a b, SameTower K (construct a) (construct b) := by
  let z : Fin n := ⟨0,by omega⟩
  let B := Deck.fin n
  obtain ⟨c,h⟩ := family_spec complete (B.prod B) z (fun i => (i,z))
    (fun _ _ e => (Prod.mk.inj e).1) (fun a => balanced z a.label)
    (by intro a i j; rw [marked_row,marked_row,a.label_iff])
  exact ⟨_,_,_,_,expanded z,c,h,fun a b => balanced_isometry K B B z a.label b.label⟩

namespace Bits
def rights : Deck Bool 2 := ⟨[false,true],by intro x; cases x <;> simp,by simp,rfl⟩
def lefts (m : Nat) := (Deck.fin m).prod rights
def layout (m : Nat) := floorLayout (lefts m) rights
def net (u : Fin m → Bool) := floorNet (lefts m) rights (balanced false u)
def instanceOf (u : Fin m → Bool) := makeProgram (layout m) (net u)
def common (m : Nat) := probe (layout m) (net (fun _ => false)) (.inr true)
def label (i : Fin m) := probe (layout m) (net (fun _ => false)) (.inl (i,false))

theorem independent_bits (complete : CompleteD K) (m : Nat) :
    (∀ u v : Fin m → Bool, SameTower K (instanceOf u) (instanceOf v)) ∧
    (∀ (u : Fin m → Bool) i, (instanceOf u).diagram.solve (label i) (common m) = some (5/2,u i)) ∧
    (∀ (u : Fin m → Bool) i, ∀ t : K, 0 ≤ t →
      (ArcD (SafeMargin (instanceOf u).Region t)
        (embedPointD (label i)) (embedPointD (common m)) ↔ t < 5/2 ∨ t = 5/2 ∧ u i = true)) := by
  refine ⟨fun u v => balanced_isometry K (Deck.fin m) rights false u v,?_,?_⟩
  · intro u i
    have h := floor_fans (lefts m) rights (balanced false u)
    have q := h.solver_pair_answer complete (layout m) (i,false) (.inl (i,false)) (.inr true)
    apply q.trans
    simp [colour,marked_row,rho,floorNet]
  intro u i t nt
  have h := floor_fans (lefts m) rights (balanced false u)
  have q := h.physical_matrix complete (i,false) true (layout m) (.inl (i,false)) (.inr true) nt
  apply q.trans
  simp [colour,marked_row,rho,floorNet]
  grind

end Bits
end Station
end CriticalLayers
