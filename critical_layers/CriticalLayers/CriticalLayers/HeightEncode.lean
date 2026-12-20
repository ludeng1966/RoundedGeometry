import CriticalLayers.HeightDecode

/-! Restrict endpoint relations to child representatives and recover
them exactly. This proves a bijection with independent local selections. -/
open Lean.Grind Std RN
namespace CriticalLayers.Profile
open Station FiltrationCode
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
variable {n : Nat} {H : Matrix K n} {B : Bits n} {i j k : Fin n} {r : K} {full : Bool}
variable [DecidableLE K] [DecidableLT K] [DecidableEq K]
variable {z : K × Fin n}


abbrev Completion (H : Matrix K n) (full : Bool) := {B // Standard H full B}

variable (g : Good H)
include g

omit [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] [DecidableLT K] in
theorem nonnegative_event (m : z ∈ events H) : 0 ≤ z.1 := by
  obtain ⟨i,j,e⟩ := event_origin m
  rw [← e]
  exact g.nonneg _ _

def separateAt (g : Good H) (Q : Completion H full) : Schedule H full := fun z m => {
  rel := fun i j => i ∈ children H z ∧ j ∈ children H z ∧ link H Q.val z.1 i j
  rev := fun _ _ e => ⟨e.2.1,e.1,Q.property.1.rev (nonnegative_event g m) e.2.2⟩
  join := fun _ _ _ a b => ⟨a.1,b.2.1,
    Q.property.1.join (nonnegative_event g m) a.2.2 b.2.2⟩
  inside := fun _ _ e => e.1
  required := by
    intro i h o
    refine ⟨h,h,?_⟩
    have le := (mem_child.mp h).1
    by_cases eq : H i i = z.1
    · have f : full=false := by
        by_cases b : full=true
        · exact False.elim (o (mem_optional.mpr ⟨h,b,eq⟩))
        exact Bool.eq_false_iff.mpr b
      exact .inr ⟨eq.symm,Q.property.2 f _⟩
    exact .inl (by grind)
}

omit [DecidableLE K] [DecidableEq K] in
theorem from_children (ok : Coherent H B) (nr : 0 ≤ r) (i j : Fin n) :
    link H B r (leaderAt H r i) (leaderAt H r j) ↔ link H B r i j := by
  have reduce (u v : Fin n) : link H B r (leaderAt H r u) v ↔ link H B r u v := by
    rcases g.own r u with e | l
    · rw [← e]
    have edge : link H B r u (leaderAt H r u) := .inl l
    exact ⟨ok.join nr edge,ok.join nr (ok.rev nr edge)⟩
  rw [reduce]
  exact ⟨fun w => ok.rev nr ((reduce j i).mp (ok.rev nr w)),
    fun w => ok.rev nr ((reduce j i).mpr (ok.rev nr w))⟩

theorem combine_separate (Q : Completion H full) :
    combine (separateAt g Q) = Q.val := by
  funext i j
  apply Bool.eq_iff_iff.mpr
  have le : H i j ≤ H j j := by rw [g.symm]; exact g.diagonal _ _
  have h := g.child (g.diagonal i j)
  have t := g.child le
  have e := (g.parents (H i j) i j).mpr (.inr (le_refl _))
  rw [← e] at t
  rw [test_bit,at_event _ (show (H i j,parent H (H i j) i) ∈ events H from in_events _ _ _)]
  simp only [separateAt,h,t,true_and]
  rw [from_children g Q.property.1 (g.nonneg i j),link,within]
  grind

theorem separate_combine (A : Schedule H full) :
    separateAt g ⟨combine A,combine_standard g A⟩ = A := by
  funext z m
  apply Selection.ext
  intro i j
  have test (a : i ∈ children H z) (b : j ∈ children H z) :
      link H (combine A) z.1 i j ↔ (A z m).rel i j := by
    obtain ⟨r,k⟩ := z
    obtain ⟨u,v,w⟩ := mem_child.mp a
    obtain ⟨_,p,q⟩ := mem_child.mp b
    dsimp only at u v w p q ⊢
    have le : r ≤ H i j := by
      rcases (g.parents r i j).mp (v.trans p.symm) with e|h
      · rwa [← e]
      exact h
    have mm : (r,parent H r i) ∈ events H := by rwa [v]
    rw [local_link g A mm le]
    unfold on
    rw [v,w,q]
    exact ⟨fun ⟨_,h⟩ => h,fun h => ⟨m,h⟩⟩
  constructor
  · rintro ⟨a,b,h⟩
    exact (test a b).mp h
  intro h
  have a := (A z m).inside h
  have b := (A z m).inside ((A z m).rev h)
  exact ⟨a,b,(test a b).mpr h⟩

theorem completion_count (full : Bool) : Nonempty (Deck (Completion H full) (cost H full)) := by
  obtain ⟨A⟩ := product_count H full
  exact ⟨via A (fun z => ⟨combine z,combine_standard g z⟩) (separateAt g)
    (separate_combine g) (fun Q => Subtype.ext (combine_separate g Q))⟩

end CriticalLayers.Profile
