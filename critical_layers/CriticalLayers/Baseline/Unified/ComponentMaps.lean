import Unified.Persistence

/-! The natural map on connected components induced by T ⊆ S.
The witnesses for T can be reused, literally unchanged, in S. -/
open Lean.Grind Std
namespace Unified
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
open RN Wiring
variable {d : Nat}

open Margin
namespace Filtration
variable {S T : VecD K d → Prop} {W : CutsD K d} {p q : VecD K d}
variable {s t u r : K} {n : Nat}
variable {U : VecD K d → Prop} {V : CutsD K d}

structure Preserves (S T : VecD K d → Prop) : Prop where
  sub : ∀ x, T x → S x
  reflects : ∀ {p q}, T p → T q → SameComponentD S p q → SameComponentD T p q
  meets : ∀ p, S p → ∃ q, T q ∧ SameComponentD S p q

theorem push (sub : ∀ x, T x → S x) (z : SameComponentD T p q) :
    SameComponentD S p q := by
  obtain ⟨B,l,r,inT,h⟩ := z
  exact ⟨B,l,r,fun x v => sub x (inT x v),h⟩

theorem Preserves.iff (h : Preserves S T) (x : T p) (y : T q) :
    SameComponentD S p q ↔ SameComponentD T p q :=
  ⟨h.reflects x y,push h.sub⟩

theorem Preserves.comp (a : Preserves S T) (b : Preserves T U) : Preserves S U := by
  refine ⟨fun x u => a.sub x (b.sub x u),?_,?_⟩
  · intro x y m n h
    exact b.reflects m n (a.reflects (b.sub _ m) (b.sub _ n) h)
  intro p sp
  obtain ⟨q,tq,u⟩ := a.meets p sp
  obtain ⟨r,ur,v⟩ := b.meets q tq
  exact ⟨r,ur,u.trans (push a.sub v)⟩

theorem Preserves.reps (h : Preserves S T) {L : List (VecD K d)}
    (z : Reps T (SameComponentD T) L) : Reps S (SameComponentD S) L := by
  refine ⟨fun x m => h.sub x (z.inside _ m),?_,?_⟩
  · intro x sx
    obtain ⟨y,m,w⟩ := h.meets x sx
    obtain ⟨u,v,j⟩ := z.covers y m
    exact ⟨u,v,w.trans (push h.sub j)⟩
  exact z.distinct.imp_of_mem fun x y e r => e (h.reflects (z.inside _ x) (z.inside _ y) r)

theorem Preserves.counts (h : Preserves S T) : Components S n ↔ Components T n := by
  constructor
  · intro c
    have ex (x) : ∃ y, S x → T y ∧ SameComponentD S x y := by
      by_cases m : S x
      · obtain ⟨y,v,a⟩ := h.meets x m
        exact ⟨y,fun _ => ⟨v,a⟩⟩
      exact ⟨x,fun k => False.elim (m k)⟩
    let f := fun x => Classical.choose (ex x)
    have k (x) (m : S x) : T (f x) ∧ SameComponentD S x (f x) :=
      Classical.choose_spec (ex x) m
    apply c.transport (componentClasses _) f (fun x m => (k x m).1)
    · intro x y m r
      obtain ⟨u,v⟩ := k x m
      obtain ⟨w,b⟩ := k y r
      rw [← h.iff u w]
      exact ⟨fun j => (v.trans j).trans b.flipped,fun j => (v.flipped.trans j).trans b⟩
    intro y ty
    obtain ⟨m,r⟩ := k y (h.sub _ ty)
    exact ⟨y,h.sub _ ty,h.reflects ty m r⟩
  rintro ⟨L,z,k⟩
  exact ⟨L,h.reps z,k⟩

theorem Regular.preserves (h : Regular W s t) (complete : CompleteD K)
    {A : K → VecD K d → Prop} (a : Family W A) : Preserves (A s) (A t) := by
  have ps := h.positive
  have le := h.ordered
  have I := h.equivalence a
  refine ⟨I.sub,fun {_ _} z v => (I.components le complete
    (a.grid s ps) (a.grid t (by grind)) z v).mp,?_⟩
  intro x m
  obtain ⟨y,k,b⟩ := I.meets le m
  exact ⟨y,k,b.same complete⟩

/-- Only the open interval is required to be free of events.
Both endpoints may themselves be collisions. -/
structure Gap (W : CutsD K d) (s t : K) : Prop where
  nonneg : 0 ≤ s
  lt : s < t
  exclude : ∀ i, ∀ a ∈ W i, ∀ b ∈ W i, a < b → (b-a)/2 ≤ s ∨ t ≤ (b-a)/2

theorem Gap.regular (h : Gap W s t) (l : s < u) (m : u ≤ r) (k : r < t) :
    Regular W u r := by
  refine ⟨by have := h.nonneg; grind,m,?_⟩
  intro i a ha b hb ab
  have := h.exclude i _ ha _ hb ab
  grind

end Filtration
end Unified
