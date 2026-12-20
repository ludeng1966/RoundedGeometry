import RN32Proof.DAGCore
open Lean.Grind Std
namespace RN
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]

variable {f : Rat → K} {s : Stmt} {d : Nat}
def liftTransitD (f : Rat → K) (v : TransitD Rat d) : TransitD K d :=
  ⟨v.source,⟨fun i => f (v.tile.lo i),fun i => f (v.tile.hi i)⟩,fun i => f (v.dest i)⟩

omit [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] in
theorem evidence_liftD (h : RationalLineD f) (v : TransitD Rat (Dim s)) :
    EvidenceD s dyadicD (liftTransitD f v) ↔ EvidenceD s dyadicD v := by
  obtain ⟨src,t,x⟩ := v
  cases src <;> simp only [EvidenceD,liftTransitD,BoundedD,StarOKD,GateOKD,BlockOKD,
    SubAxisD,CoreTileD,wallAxisD,h.units,h.order]

theorem rational_traceD (h : RationalLineD f) (g : GoodD s)
    {x : VecD Rat (Dim s)} {xs : List (TransitD Rat (Dim s))} {r : Rat}
    (ok : feedD s dyadicD r x xs) (ne : xs ≠ [])
    {z} (v : TraceD (fun i => f (x i)) (xs.map (liftTransitD f)) z) :
    ∀ y, BallD z (f r) y → PhysicalD s (dyadicD (K:=K)) y := by
  induction xs generalizing x with
  | nil => contradiction
  | cons t ts ih =>
    simp only [feedD,Bool.and_eq_true,checkLegD,checkWithD,decide_eq_true_eq] at ok
    have leg (a : SegmentD (fun i => f (x i)) (liftTransitD f t).dest z) :
        ∀ y, BallD z (f r) y → PhysicalD s (dyadicD (K:=K)) y := by
      intro y hy
      apply evidence_safeD dyadic_orderD g ((evidence_liftD h t).mpr ok.1.1.1.1)
      intro i
      have m : f (t.tile.lo i)+f r ≤ f (x i) ∧ f (x i)+f r ≤ f (t.tile.hi i) ∧
          f (t.tile.lo i)+f r ≤ f (t.dest i) ∧ f (t.dest i)+f r ≤ f (t.tile.hi i) := by
        simp only [h.add,h.order];exact ok.1.2 i
      have b := a i
      have c := hy i
      simp only [liftTransitD] at b ⊢
      grind
    rw [List.map_cons,TraceD] at v
    rcases v with u|u
    · exact leg u
    by_cases e : ts = []
    · subst ts;change z = (liftTransitD f t).dest at u;subst z
      exact leg (fun i => by grind)
    exact ih ok.2 e u

theorem rational_tubeD (h : RationalLineD f) (g : GoodD s)
    {xs : List (TransitD Rat (Dim s))} {r ρ : Rat}
    (ok : verifyTubeD s dyadicD r xs = some ρ) :
    0 < f ρ ∧ ∀ z, TraceD (PinD s dyadicD 0) (xs.map (liftTransitD f)) z →
    ∀ y, BallD z (f ρ) y → PhysicalD s dyadicD y ∧ InteriorD (PhysicalD s dyadicD) y := by
  unfold verifyTubeD at ok
  split at ok
  · rename_i test
    cases ok
    simp only [Bool.and_eq_true,decide_eq_true_eq] at test
    have ne : xs ≠ [] := by intro e;subst xs;have := test.1.2;contradiction
    have pos : 0 < f r := by
      have a := h.order r 0
      rw [h.zero] at a
      have p := test.1.1
      grind
    refine ⟨pos,?_⟩
    intro z v y b
    have eq : PinD s (dyadicD (K:=K)) 0 = fun i => f (PinD s dyadicD 0 i) :=
      funext fun _ => h.units _
    rw [eq] at v
    have t := rational_traceD h g test.2 ne v
    exact ⟨t y b,ball_interiorD t y b⟩
  · contradiction
end RN
