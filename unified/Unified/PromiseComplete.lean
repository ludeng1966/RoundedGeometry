import Unified.PromiseQReduction

/-!
For an arbitrary legal instance, the least-upper-bound promise and
the endpoint bit characterize the full spectrum. This also links the
indexed decision procedure to the pre-existing exact diagram solver.
-/
open Lean.Grind Std
namespace Unified
open RN Wiring
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
namespace Rails
namespace Endpoint
open Bits
variable {s : Stream} {I : Instance} {b : Bool}

def Shape (I : Instance) (b : Bool) (K : Type) [LE K] [LT K] [Field K] :=
  ∀ r : K, I.R r ↔ 0 ≤ r ∧ (r < 1 ∨ (r=1 ∧ b=true))

theorem below_one (u : SupOne (I.R (K:=K))) {r : K} (n : 0 ≤ r) (l : r < 1) :
    I.R r := by
  apply Classical.byContradiction
  intro h
  have a : 1 ≤ r := by
    apply u.2
    intro q t
    by_cases lt : r ≤ q
    · exact False.elim (h ⟨n,t.2.down lt⟩)
    grind
  grind

theorem shape_iff (I : Instance) (b : Bool) :
    Shape I b K ↔ SupOne (I.R (K:=K)) ∧ (I.R (1:K) ↔ b=true) := by
  constructor
  · intro h
    refine ⟨⟨fun r t => ?_,?_⟩,?_⟩
    · have := (h r).mp t; grind
    · intro z u
      have n := u 0 ((h 0).mpr (by grind))
      by_cases lt : z < 1
      · have := u ((z+1)/2) ((h _).mpr (by grind)); grind
      grind
    rw [h]; grind
  rintro ⟨g,m⟩ r
  constructor
  · intro q
    have := g.1 _ q
    refine ⟨q.1,?_⟩
    by_cases eq : r=1
    · exact .inr ⟨eq,m.mp (eq ▸ q)⟩
    exact .inl (by grind)
  rintro ⟨n,w|⟨rfl,w⟩⟩
  · exact below_one g n w
  exact m.mpr w

theorem code_shape :
    CodeClass K s b ↔ ∃ I, readBits3 s = some I ∧ I.Legal ∧ Shape I b K := by
  simp only [CodeClass,shape_iff]

theorem exact_answer_iff (complete : CompleteD K) (I : Instance) (b : Bool) :
    I.body.diagram.solve I.source I.target = some (1,b) ↔ Shape I b K := by
  constructor
  · intro eq r
    have h := I.body.spectrum complete (by decide) I.source I.target r
    rw [eq,reportsD,rat_oneD] at h
    exact h
  intro h
  apply (I.body.correct complete (by decide) I.source I.target).unique
  rw [AnswerSpecD,rat_oneD]
  obtain ⟨sup,last⟩ := (shape_iff I b).mp h
  refine ⟨⟨?_,by grind,fun _ n l => (below_one sup n l).2,
    fun _ n w => sup.1 _ ⟨n,w⟩⟩,?_⟩
  · have z := (below_one sup (r:=0) (by grind) (by grind)).2
    rwa [safe_zeroD] at z
  rw [← last]
  exact and_iff_right (by grind : (0:K) ≤ 1)

theorem code_answer (complete : CompleteD K) :
    CodeClass K s b ↔ ∃ I, readBits3 s = some I ∧ I.Legal ∧
      I.body.diagram.solve I.source I.target = some (1,b) := by
  simp only [code_shape,exact_answer_iff complete]

theorem agreement (complete : CompleteD K) (h : readBits3 s = some I)
    (u : SupOne (I.R (K:=K))) :
    I.body.diagram.solve I.source I.target = some (1, Upper.decideOne s) := by
  apply (exact_answer_iff complete I _).mpr
  exact (shape_iff _ _).mpr ⟨u,(Upper.decision_iff complete h).symm⟩

/-- For arbitrary nested QBF input strings, including malformed ones,
the indexed search halts on a promised instance with the correct bit. -/
theorem end_to_end (complete : CompleteD K) (s : Stream) :
    (Q.reduce s).length ≤ Q.bound s.length ∧
    ∃ I, readBits3 (Q.reduce s) = some I ∧ I.Legal ∧
      SupOne (I.R (K:=K)) ∧
      (∀ r : K, I.R r ↔ 0 ≤ r ∧ (r < 1 ∨ (r=1 ∧ Q.AcceptTree s))) ∧
      (∀ b : Bool, ∀ r : K, 0 ≤ r →
        (SafeMargin I.body.Region r (embedPointD (if b then I.target else I.source)) ↔ r ≤ 1)) ∧
      SearchBounds (Q.reduce s) I ∧
      Upper.Runs I (Upper.initial (Upper.depthBound (Q.reduce s).length))
        (.done (Upper.decideOne (Q.reduce s)),[]) ∧
      (Upper.decideOne (Q.reduce s) = true ↔ Q.AcceptTree s) ∧
      I.body.diagram.solve I.source I.target = some (1,Upper.decideOne (Q.reduce s)) := by
  obtain ⟨len,_,_,I,h,l,u,f,p⟩ := Q.spectrum complete s
  exact ⟨len,I,h,l,u,f,p,search_bounds h,Upper.terminate h,Q.decision complete s,
    agreement complete h u⟩


end Endpoint
end Rails
end Unified
