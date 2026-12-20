import CriticalLayers.Partitions

/-! One generator, one box and one table of absolute probes are chosen
before the equivalence relation, radius, or pair. -/
open Lean.Grind Std RN Unified
namespace CriticalLayers
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
variable {d : Nat}
open Wiring Margin
namespace Station
variable {P Q J : Type} [DecidableEq P] [DecidableEq Q] [DecidableEq J]
variable {n m d : Nat} {f : P → Q} {G : Net (P ⊕ Q) J} {r : K}
open Quotients

open Classical in
structure Realization (n total words : Nat) (lo hi : VecD Rat (total+1+1))
    (pins : Fin n → VecD Rat (total+1+1)) (port : Fin (total+1+1))
    (build : Partition n → Program (total+1+1)) (c : VecD K (total+1+1) → K) : Prop where
  shape : ∀ a, Star (build a) ∧ (build a).words.length = words ∧
    (build a).lo = lo ∧ (build a).hi = hi
  fixed : ∀ a b, template port (build a) = template port (build b)
  common : ∀ a, FieldOf (build a).Region c
  all_counts : ∀ a (mode : Mode) (r : K), 0 ≤ r →
    Components (mode.track (build a).Region r) (counts total n false mode r)
  safe : ∀ a i, SafeMargin (build a).Region (3:K) (embedPointD (pins i))
  spectrum : ∀ a i j (r : K), 0 ≤ r →
    (ArcD (SafeMargin (build a).Region r) (embedPointD (pins i)) (embedPointD (pins j)) ↔
      r ≤ 3 ∧ (i=j ∨ r < 5/2 ∨ r = 5/2 ∧ a.rel i j))
  answer : ∀ a i j, (build a).diagram.solve (pins i) (pins j) =
    if i=j then some (3,true) else some (5/2,decide (a.rel i j))

def pinTable (A : Deck P m) (n : Nat) (z : Fin n) (embed : Fin n → P) (i : Fin n) :=
  probe (floorLayout A (Deck.fin n)) (floorNet A (Deck.fin n) (fun _ => z)) (.inl (embed i))

def family (A : Deck P m) (assignment : Partition n → P → Fin n) (a : Partition n) :=
  floorProgram A (Deck.fin n) (assignment a)

theorem family_spec (complete : CompleteD K) (A : Deck P m) (z : Fin n)
    (embed : Fin n → P) (inj : ∀ i j, embed i = embed j → i = j)
    (assignment : Partition n → P → Fin n)
    (realizes : ∀ a i j, assignment a (embed i) = assignment a (embed j) ↔ a.rel i j) :
    let base := family A assignment (Partition.diagonal n)
    ∃ c : VecD K (m+n+1+1) → K, Realization n (m+n) (m+n+2*(m*n)) base.lo base.hi
      (pinTable A n z embed) ((floorLayout A (Deck.fin n)).Y 0) (family A assignment) c := by
  classical
  let B := Deck.fin n
  let L := floorLayout A B
  have h (a) := floor_fans A B (assignment a)
  obtain ⟨c,field⟩ := floor_fields complete A B (fun _ => z)
  refine ⟨c,?_,fun a b => fixed_template A B (assignment a) (assignment b),
    fun a => field (assignment a),?_,?_,?_,?_⟩
  · intro a
    exact ⟨star_shape L (floorNet A B (assignment a)),floor_size A B _,rfl,rfl⟩
  · intro a mode r n0
    exact (h a).all_radii_counts complete (embed z) B L mode n0
  · intro a i
    exact (physical_safe (by grind : (0:K) ≤ 3) L (floorNet A B (assignment a))
      (.inl (embed i))).mpr (by grind)
  · intro a i j r n0
    have q := (h a).physical_matrix complete (embed z) z L (.inl (embed i)) (.inl (embed j)) n0
    apply q.trans
    have eq := realizes a i j
    have := inj i j
    change _ ↔ _
    simp only [Sum.inl.injEq,colour,Sum.elim_inl,floorNet,rho,Bool.false_eq_true,ite_false]
    grind
  intro a i j
  have sol := (h a).solver_matrix complete L (embed i) (embed j)
  apply sol.trans
  by_cases w : i=j
  · subst j; simp
  have ne : embed i ≠ embed j := fun v => w (inj i j v)
  simp only [ite_eq_right w,ite_eq_right ne]
  have e : decide (assignment a (embed i) = assignment a (embed j)) = decide (a.rel i j) := by
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_iff,decide_eq_true_iff]
    exact realizes a i j
  rw [e]
  rfl

noncomputable def build (n : Nat) := family (Deck.fin n) (fun a : Partition n => a.label)

theorem realize_partition (complete : CompleteD K) (n : Nat) (hn : 2 ≤ n) :
    ∃ lo hi pins port construct, ∃ c : VecD K (n+n+1+1) → K,
      construct = build n ∧ Realization n (n+n) (n+n+2*(n*n)) lo hi pins port construct c := by
  let z : Fin n := ⟨0,by omega⟩
  obtain ⟨c,h⟩ := family_spec complete (Deck.fin n) z id (fun _ _ e => e)
    (fun a => a.label) (fun a => a.label_iff)
  exact ⟨_,_,_,_,build n,c,rfl,h⟩

namespace Realization
variable {s w : Nat} {lo hi : VecD Rat (s+1+1)} {pins : Fin n → VecD Rat (s+1+1)}
variable {port : Fin (s+1+1)} {make : Partition n → Program (s+1+1)}
variable {c : VecD K (s+1+1) → K}

theorem fixed_summary (h : Realization n s w lo hi pins port make c)
    (complete : CompleteD K) (a b : Partition n) :
    (∀ t : K, SafeMargin (InteriorD (make a).Region) t = SafeMargin (InteriorD (make b).Region) t) ∧
    (∀ t : K, 0 < t → SafeOpenD (make a).Region t = SafeOpenD (make b).Region t) ∧
    (∀ mode : Mode, ∀ t : K, 0 ≤ t → ∀ k,
      Components (mode.track (make a).Region t) k ↔ Components (mode.track (make b).Region t) k) ∧
    (∀ i j, ∀ t : K, 0 ≤ t → t ≠ 5/2 →
      (ArcD (SafeMargin (make a).Region t) (embedPointD (pins i)) (embedPointD (pins j)) ↔
       ArcD (SafeMargin (make b).Region t) (embedPointD (pins i)) (embedPointD (pins j)))) := by
  have eq := (distance_iff_interior complete (h.common a) (h.common b)).mp rfl
  refine ⟨fun _ => by rw [eq],fun _ _ => limit_of_interior eq _,?_,?_⟩
  · intro mode t pos k
    have x := h.all_counts a mode t pos
    have y := h.all_counts b mode t pos
    exact ⟨fun z => (components_unique x z) ▸ y,fun z => (components_unique y z) ▸ x⟩
  intro i j t pos ne
  rw [h.spectrum a i j t pos,h.spectrum b i j t pos]
  grind

theorem critical_labels (h : Realization n s w lo hi pins port make c)
    (a : Partition n) (i j : Fin n) :
    ArcD (SafeMargin (make a).Region (5/2:K)) (embedPointD (pins i)) (embedPointD (pins j)) ↔
      a.rel i j := by
  rw [h.spectrum _ _ _ _ (by grind)]
  have := a.laws.refl i
  grind

theorem pair_exact (h : Realization n s w lo hi pins port make c)
    (a : Partition n) {i j : Fin n} (ne : i ≠ j) (n0 : 0 ≤ r) :
    ArcD (SafeMargin (make a).Region r) (embedPointD (pins i)) (embedPointD (pins j)) ↔
      r < 5/2 ∨ r = 5/2 ∧ a.rel i j := by
  rw [h.spectrum _ _ _ _ n0]; grind

theorem pin_injective (h : Realization n s w lo hi pins port make c)
    {i j : Fin n} (e : pins i = pins j) : i = j := by
  let z := Partition.diagonal n
  have m := (PolyD.point (h.safe z i)).arc
  have w := (h.spectrum z i j 3 (by grind)).mp (by rwa [← e])
  grind

end Realization
end Station
end CriticalLayers
