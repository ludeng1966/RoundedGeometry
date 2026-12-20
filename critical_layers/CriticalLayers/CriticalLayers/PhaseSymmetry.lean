import CriticalLayers.BothAxes
import CriticalLayers.Observation

/-! The two-sided construction works with internal control axes too.
Unlike the boundary construction, the fixed spatial data are local. -/
open Lean.Grind Std RN Unified
namespace CriticalLayers
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
variable {d : Nat}
open Wiring Margin
namespace Station
variable {P Q J : Type} [DecidableEq P] [DecidableEq Q] [DecidableEq J]
variable {n m d : Nat} {f : P → Q} {G : Net (P ⊕ Q) J} {r : K}

open Quotients
namespace Phase

def onPorts (σ : Perm P) (Q : Type) : Perm (P × Q) :=
  ⟨fun p => (σ.toFun p.1,p.2),fun p => (σ.inv p.1,p.2),
    fun p => by simp [σ.left],fun p => by simp [σ.right]⟩

omit [DecidableEq P] in
theorem reindex (A : Deck P m) (B : Deck Q n) (p : P) (q : Q) (f g : P → Q) (σ : Perm P)
    (eq : ∀ x, g (σ.toFun x) = f x) :
    Reindex (phaseNet A B p q f) (phaseNet A B p q g) (σ.onLeft Q) (onPorts σ Q) := by
  refine ⟨rfl,?_,?_,?_,?_⟩
  · intro e; simp [phaseNet,onPorts,eq]
  · intro i j; cases i <;> cases j <;> simp [phaseNet,directed_iff,cross,Perm.onLeft]
  · intro i j h
    have a := (directed_iff A B i j).mp h
    cases i <;> cases j <;> simp [cross,phaseNet,edgePort,onPorts,Perm.onLeft] at *
  intro i j h
  have a := (directed_iff A B i j).mp h
  cases i <;> cases j <;> simp [cross,Net.live,phaseNet,edgePort,Perm.onLeft,eq] at *

def program (A : Deck P m) (B : Deck Q n) (p : P) (q : Q) (f : P → Q) :=
  makeProgram (phaseLayout A B) (phaseNet A B p q f)

theorem all_tracks (K : Type) [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K]
    [OrderedRing K] (A : Deck P m) (B : Deck Q n) (p : P) (q : Q) (f g : P → Q) (σ : Perm P)
    (eq : ∀ x, g (σ.toFun x) = f x) :
    SameTower K (program A B p q f) (program A B p q g) :=
  ⟨_,((reindex A B p q f g σ eq).physical_map (phaseLayout A B)).track⟩

open Capacity

def layout (n : Nat) := phaseLayout (seats n) (Deck.fin n)
noncomputable def net (z : Fin n) (a : Partition n) :=
  phaseNet (seats n) (Deck.fin n) (designated z) z (assign a.label)
noncomputable def build (z : Fin n) (a : Partition n) := makeProgram (layout n) (net z a)
def pins (K : Type) [Field K] (i : Fin n) := pin K (layout n) true (.inl (designated i))
noncomputable def points (z : Fin n) (a : Partition n) (i : Fin n) :=
  probe (layout n) (net z a) (.inl (designated i))

theorem symmetry (K : Type) [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K]
    [Field K] [OrderedRing K] (z : Fin n) (a b : Partition n) :
    SameTower K (build z a) (build z b) :=
  all_tracks K (seats n) (Deck.fin n) (designated z) z _ _ _ (move_ok a.label b.label)

theorem relation (a : Partition n) (i j : Fin n) :
    assign a.label (designated i) = assign a.label (designated j) ↔ a.rel i j :=
  (assigned_iff ..).trans (a.label_iff ..)

theorem matrix (complete : CompleteD K) (z : Fin n) (a : Partition n) (i j : Fin n)
    (n0 : 0 ≤ r) :
    ArcD (SafeMargin (build z a).Region r)
      (embedPointD (points z a i)) (embedPointD (points z a j)) ↔
       r ≤ 3 ∧ (i=j ∨ r < 2 ∨ r = 2 ∧ a.rel i j) := by
  have h := phase_fans (seats n) (Deck.fin n) (designated z) z (assign a.label)
  apply (h.physical_matrix complete (designated z) z (layout n)
    (.inl (designated i)) (.inl (designated j)) n0).trans
  simp only [phaseNet,rho,ite_true,Sum.inl.injEq,colour,Sum.elim_inl,relation]
  have := designated_inj i j
  grind

theorem shifted (z : Fin n) (a : Partition n) (i : Fin n) :
    embedPointD (K:=K) (points z a i) = absolute (layout n) (net z a) (pins K i) :=
  embed_probe _ _ _

theorem local_matrix (complete : CompleteD K) (z : Fin n) (a : Partition n) (i j : Fin n)
    (n0 : 0 ≤ r) :
    ArcD (SafeMargin (Region (layout n) (net z a)) r) (pins K i) (pins K j) ↔
      r ≤ 3 ∧ (i=j ∨ r < 2 ∨ r = 2 ∧ a.rel i j) := by
  rw [← matrix complete z a i j n0,shifted,shifted]
  exact ((physical _ _).margin r).arc

theorem inside_path (complete : CompleteD K) (z : Fin n) (a : Partition n) (i j : Fin n)
    (e : a.rel i j) :
    let U := build z a
    ArcD (fun x => SafeMargin U.Region 2 x ∧ SafeMargin (InteriorD (Internal.PhysicalBox U)) 2 x)
      (embedPointD (K:=K) (points z a i)) (embedPointD (points z a j)) := by
  have p := (matrix complete z a i j (by grind : (0:K) ≤ 2)).mpr (by grind)
  have w := (physical_path complete (by grind : (0:K) ≤ 2) (layout n) (net z a)
    (.inl (designated i)) (.inl (designated j))).mp p
  exact Internal.critical_inside rfl (layout n) w.2

end Phase
end Station
end CriticalLayers
