import Unified.PromiseComplexity

/-! Checking the promise itself at the same unit radius. The usual
closed query determines the endpoint. Two other queries determine
whether 1 is the least upper bound, without a candidate search. -/
open Lean.Grind Std RN
namespace Unified
namespace Rails
namespace Endpoint
namespace Classify
open Wiring Bits Upper
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
variable {I : Instance} {s : Stream} {a b : VecD Rat 3} {i j d : Nat}

def Below (I : Instance) (K : Type) [LE K] [LT K] [Field K] :=
  ArcD (SafeOpenD I.body.Region (1:K)) (embedPointD I.source) (embedPointD I.target)

def Above (I : Instance) (K : Type) [LE K] [LT K] [Field K] :=
  ArcD (SafeMargin (InteriorD I.body.Region) (1:K))
    (embedPointD I.source) (embedPointD I.target)

theorem below_iff (complete : CompleteD K) (I : Instance) :
    Below I K ↔ ∀ r : K, 0 ≤ r → r < 1 → I.R r := by
  constructor
  · exact fun w r n h => ⟨n,w.mono (fun _ u => (safe_open_iff_lower (by grind : (0:K)<1)).mp u r n h)⟩
  intro h
  have g := I.body.diagram.grid (K:=K)
  have box := I.body.diagram.bounded (K:=K)
  rw [Program.semantics] at g box
  have lo : LowerPathsD I.body.Region (embedPointD I.source) (embedPointD I.target) (1:K) :=
    fun r n l => (h r n l).2
  exact ((g.open_grid (by grind : (0:K)<1)).component_poly
    (lower_to_connectedD complete box (by grind) lo)).arc

theorem above_iff (complete : CompleteD K) (I : Instance) :
    Above I K ↔ ∃ r : K, 1 < r ∧ I.R r := by
  rw [Above,arc_thickening_iffD complete (by grind)]
  constructor
  · rintro ⟨r,l,m⟩
    exact ⟨r,l,by grind,m⟩
  rintro ⟨r,l,_,m⟩
  exact ⟨r,l,m⟩

theorem promise_iff (complete : CompleteD K) (I : Instance) :
    SupOne (I.R (K:=K)) ↔ Below I K ∧ ¬ Above I K := by
  rw [below_iff complete,above_iff complete]
  constructor
  · intro u
    refine ⟨fun _ n l => below_one u n l,?_⟩
    rintro ⟨r,w,m⟩
    have := u.1 r m
    grind
  rintro ⟨l,h⟩
  constructor
  · intro r q
    by_cases z : 1 < r
    · exact False.elim (h ⟨r,z,q⟩)
    grind
  intro z u
  have := u 0 (l _ (by grind) (by grind))
  by_cases e : z < 1
  · have := u ((z+1)/2) (l _ (by grind) (by grind))
    grind
  grind

theorem precise_yes (complete : CompleteD K) (I : Instance) :
    Yes (I.R (K:=K)) ↔ I.R (1:K) ∧ ¬ Above I K := by
  rw [Yes,promise_iff complete,below_iff complete]
  exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨fun _ n l => ⟨n,h.1.2.down (by grind)⟩,h.2⟩,h.1⟩⟩

theorem precise_no (complete : CompleteD K) (I : Instance) :
    No (I.R (K:=K)) ↔ Below I K ∧ ¬ I.R (1:K) := by
  rw [No,promise_iff complete,above_iff complete]
  constructor
  · exact fun h => ⟨h.1.1,h.2⟩
  rintro ⟨w,u⟩
  refine ⟨⟨w,?_⟩,u⟩
  rintro ⟨r,h,n,q⟩
  exact u ⟨by grind,q.down (by grind)⟩

end Classify


end Endpoint
end Rails
end Unified
