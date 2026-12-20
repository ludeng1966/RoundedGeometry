import CriticalLayers.Clique

/-! A realization theorem for any surjective assignment on one deck. -/
open Lean.Grind Std RN Unified
namespace CriticalLayers
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
variable {d : Nat}
open Wiring Margin
namespace Station
variable {P Q J : Type} [DecidableEq P] [DecidableEq Q] [DecidableEq J]
variable {n m d : Nat} {f : P → Q} {G : Net (P ⊕ Q) J} {r : K}

open Quotients
namespace Clique
variable {A : Deck P m} {i j : P}


theorem critical_reps (K : Type) [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K]
    [Field K] [OrderedRing K] (A : Deck P m) (B : Deck Q n) (f : P → Q)
    (onto : ∀ y, ∃ x, f x = y) :
    ∃ xs, Reps (fun _ => True) (Linked (net A f) (5/2:K)) xs ∧ xs.length = n := by
  let e := fun y => Classical.choose (onto y)
  have eq (y) : f (e y) = y := Classical.choose_spec (onto y)
  refine ⟨B.all.map e,⟨by simp,?_,?_⟩,by simp [B.size]⟩
  · intro v _
    exact ⟨e (f v),List.mem_map.mpr ⟨_,B.full _,rfl⟩,
      (links ..).mpr (.inr (.inr ⟨rfl,(eq _).symm⟩))⟩
  apply List.pairwise_map.mpr
  apply B.once.imp
  intro i j ne w
  have k := (links ..).mp w
  have eq' : f (e i) = f (e j) := by grind
  exact ne ((eq i).symm.trans (eq'.trans (eq j)))

theorem raw_counts (complete : CompleteD K) (A : Deck P m) (B : Deck Q n) (p : P)
    (f : P → Q) (onto : ∀ y, ∃ x, f x = y) (n0 : 0 ≤ r) :
    Components (SafeMargin (program A f).Region r) (counts m n false .closed r) := by
  let L := layout A
  let N := net A f
  simp only [counts]
  split
  · next lt =>
      have h : r < 5/2 := lt
      apply (actual_count complete n0 (by grind) L N 1).mpr
      exact ⟨[p],⟨by simp,fun i _ => ⟨p,by simp,(links ..).mpr (.inr (.inl lt))⟩,by simp⟩,rfl⟩
  next nl =>
    split
    · next eq =>
      subst r
      exact (actual_count complete (by grind) (by grind : (5/2:K) ≤ 3) L N n).mpr
        (critical_reps K A B f onto)
    next ne =>
      split
      · next cap =>
        have g : rho K N.inside < r := by change rho K false < r; grind
        exact (actual_count complete n0 cap L N m).mpr ⟨A.all,reps_upper g A,A.size⟩
      exact ((physical L N).margin r).counts.mp (above_cap L N (by grind))

theorem family (complete : CompleteD K) (A : Deck P m) (z : Fin n)
    (label : Fin n → P) (inj : ∀ i j, label i = label j → i=j)
    (u : Partition n → P → Fin n)
    (onto : ∀ a y, ∃ x, u a x = y)
    (realizes : ∀ a i j, u a (label i) = u a (label j) ↔ a.rel i j) :
    ∃ lo hi pins port, ∃ c : VecD K (m+1+1) → K,
      Realization n m (m*m) lo hi pins port (fun a => program A (u a)) c := by
  classical
  let L := layout A
  let U := fun a => net A (u a)
  let base := program A (u (Partition.diagonal n))
  let pins := fun i => probe L (U (Partition.diagonal n)) (label i)
  obtain ⟨c,field⟩ := field_exists complete (by omega) (program_bound base)
  have path (a i j) (t : K) (nt : 0 ≤ t) :
      ArcD (SafeMargin (program A (u a)).Region t) (embedPointD (pins i)) (embedPointD (pins j)) ↔
        t ≤ 3 ∧ (i=j ∨ t < 5/2 ∨ t = 5/2 ∧ a.rel i j) := by
    apply (physical_path complete nt L (U a) (label i) (label j)).trans
    rw [show U a = net A (u a) from rfl,links,realizes]
    have := inj i j
    grind
  refine ⟨base.lo,base.hi,pins,L.Y 0,c,
    fun a => ⟨star_shape L (U a),size A (u a),rfl,rfl⟩,
    fun a b => fixed A (u a) (u b),
    fun a => transfer_field field ((shared A _ (u a)).floor_interior rfl L),?_,?_,path,?_⟩
  · intro a mode r n0
    exact counts_from_closed complete (program_grid _) (program_bound _)
      (fun _ => raw_counts complete A (Deck.fin n) (label z) (u a) (onto a)) mode n0
  · intro a i
    exact (physical_safe (by grind : (0:K) ≤ 3) L (U a) (label i)).mpr (by grind)
  intro a i j
  have spec := Program.correct complete (by omega) (program A (u a)) (pins i) (pins j)
  split
  · next same =>
    apply answer_of_spectrum spec 3 true (by rw [cast3]; grind)
    intro t nt
    rw [cast3,path _ _ _ _ nt]
    grind
  next ne =>
    have e : ratLineD (K:=K) (5/2) = 5/2 := cast_rho false
    apply answer_of_spectrum spec (5/2) _ (by rw [e]; grind)
    intro t nt
    rw [e,decide_eq_true_iff,path _ _ _ _ nt]
    grind

end Clique
end Station
end CriticalLayers
