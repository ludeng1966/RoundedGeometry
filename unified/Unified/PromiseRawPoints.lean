import Unified.PromiseRecognize

/-! Indexed interior tests directly on the original grid. Repeated
representatives cause no problem, so no filtered grid is stored. -/
open Lean.Grind Std RN
namespace Unified
namespace Rails
namespace Endpoint
namespace Classify
open Wiring Bits Upper
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
variable {I : Instance} {s : Stream} {a b : VecD Rat 3} {i j d : Nat}

def rawPoints (g : Program 3) := tupleView (fun i => samples (axis g i))

theorem axis_spec (g : Program 3) (z : Fin 3) :
    (axis g z).Gives (g.diagram.cuts z) := wall_spec _ _ _

theorem raw_spec (g : Program 3) : (rawPoints g).Gives (samplePointsD g.diagram.cuts) :=
  tuple_spec _ _ (fun z => samples_spec (axis_spec g z))

def rawFace (g : Program 3) (p q : VecD Rat 3) :=
  (List.finRange 3).all fun z =>
    let v := axis g z
    every (fun k =>
      let t := v.fetch k
      decide ((q z ≤ t → p z ≤ t) ∧ (t ≤ q z → t ≤ p z))) v.size

theorem raw_face (g : Program 3) (p q : VecD Rat 3) :
    rawFace g p q = faceTestD g.diagram.cuts p q := by
  unfold rawFace faceTestD
  apply congrArg (List.all (List.finRange 3))
  funext z
  exact every_view (axis_spec g z)
    (fun t => decide ((q z ≤ t → p z ≤ t) ∧ (t ≤ q z → t ≤ p z)))

def insideCell (g : Program 3) (p : VecD Rat 3) :=
  let v := rawPoints g
  every (fun k => !rawFace g p (v.fetch k) || g.diagram.test (v.fetch k)) v.size

theorem interior_exact (g : Program 3) :
    RealizesD (insideCell g) (InteriorD (g.Region (K:=K))) := by
  have l := g.diagram.grid (K:=K)
  have h := g.diagram.realizes (K:=K)
  rw [← Program.semantics]
  intro p
  rw [show insideCell g p =
      (samplePointsD g.diagram.cuts).all (fun q => !rawFace g p q || g.diagram.test q)
      from every_view (raw_spec g) (fun q => !rawFace g p q || g.diagram.test q)]
  simp only [raw_face,List.all_eq_true,Bool.or_eq_true,Bool.not_eq_true']
  rw [l.interior_iff]
  constructor
  · intro t y hy
    obtain ⟨z,hz,c⟩ := rational_sampleD g.diagram.cuts y
    have o := (face_testD _ _ _).mpr (hy.replace (SameCellD.refl _ _) c)
    exact l _ _ c.symm ((h z).mp ((t z hz).resolve_left (by grind)))
  intro t z _
  by_cases e : faceTestD g.diagram.cuts p z
  · exact .inr ((h z).mpr (t _ ((face_testD _ _ _).mp e)))
  exact .inl (by grind)

theorem raw_budget (h : readBits3 s = some I) :
    (rawPoints I.body).size ≤ 2^(6*s.length+24) ∧
    (∀ z, (axis I.body z).size ≤ 2^(s.length+4)) ∧
    (∀ k, k < (rawPoints I.body).size → ∀ z,
      FitsRat (8*s.length+10) ((rawPoints I.body).fetch k z)) := by
  have r (z : Fin 3) : (I.body.diagram.cuts z).length+2 ≤ 2^(s.length+4) := by
    have a := (ranges (a:=I.source) I.body (read_charge h) z).2
    simp only [windowD,List.length_cons] at a; omega
  refine ⟨?_,fun z => ?_,?_⟩
  · rw [(raw_spec I.body).1,show 6*s.length+24=6*(s.length+4) by omega]
    exact sample_product _ r
  · rw [(axis_spec I.body z).1]; have := r z; omega
  intro k a z
  have m := (tuples_memD _ _).mp ((raw_spec I.body).has a) z
  exact ((sample_small (fun _ x => raw_bound h z x) m).mono (by omega)).reduced

end Classify


end Endpoint
end Rails
end Unified
