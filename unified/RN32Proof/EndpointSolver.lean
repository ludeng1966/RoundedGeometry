import RN32Proof.GridSearch

open Lean.Grind Std
namespace RN
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
variable {d : Nat} {S : VecD K d → Prop} {p q : VecD K d}
variable {V : CutsD Rat d} {a b : VecD Rat d} {f : VecD Rat d → Bool} {u v : Rat}

def interiorTestD (V : CutsD Rat d) (f : VecD Rat d → Bool) (a : VecD Rat d) :=
  (thinPointsD V).all fun y => !faceTestD V a y || f y

theorem interior_testD (g : OnGrid (embedCutsD V) S) (h : RealizesD f S) :
    RealizesD (interiorTestD V f) (InteriorD S) := by
  intro a
  simp only [interiorTestD,List.all_eq_true,Bool.or_eq_true,Bool.not_eq_true']
  rw [g.interior_iff]
  constructor
  · intro t y hy
    obtain ⟨z,hz,c⟩ := thin_sampleD V y
    have o := (face_testD _ _ _).mpr (hy.replace (SameCellD.refl _ _) c)
    exact g _ _ c.symm ((h z).mp ((t z hz).resolve_left (by grind)))
  intro t z _
  by_cases l : faceTestD V a z
  · exact .inr ((h z).mpr (t _ ((face_testD _ _ _).mp l)))
  exact .inl (by grind)

def trialD (closed : Bool) (V : CutsD Rat d) (f : VecD Rat d → Bool)
    (a b : VecD Rat d) (u : Rat) :=
  pathSearchD (shiftedD V u) (fun x => cubeTestD closed V f x u) a b

theorem shift_liftD (V : CutsD Rat d) (u : Rat) :
    embedCutsD (K:=K) (shiftedD V u) = shiftedD (embedCutsD V) (ratLineD u) := by
  funext i
  simp only [embedCutsD,shiftedD,slideD,List.map_append,List.map_map,Function.comp_def,
    rat_subD,← rationalLineD.add]

theorem rat_nonnegD (u : Rat) : 0 ≤ ratLineD (K:=K) u ↔ 0 ≤ u := by
  have e := (rationalLineD (K:=K)).order 0 u
  rwa [rationalLineD.zero] at e

theorem trial_closedD (complete : CompleteD K) (g : OnGrid (embedCutsD V) S)
    (h : RealizesD f S) (a b : VecD Rat d) (hu : 0 ≤ u) :
    trialD true V f a b u = true ↔
      ArcD (SafeMargin S (ratLineD u)) (embedPointD a) (embedPointD b) := by
  have k := g.closed_grid ((rat_nonnegD u).mpr hu)
  rw [← shift_liftD] at k
  exact path_searchD complete k (fun x => closed_testD g h x u) a b

theorem trial_strictD (complete : CompleteD K) (g : OnGrid (embedCutsD V) S)
    (h : RealizesD f S) (a b : VecD Rat d) (hu : 0 ≤ u) :
    trialD true V (interiorTestD V f) a b u = true ↔
      ArcD (SafeMargin (InteriorD S) (ratLineD u)) (embedPointD a) (embedPointD b) :=
  trial_closedD complete g.interior (interior_testD g h) a b hu

theorem trial_limitD (complete : CompleteD K) (g : OnGrid (embedCutsD V) S)
    (h : RealizesD f S) (a b : VecD Rat d) (hu : 0 < u) :
    trialD false V f a b u = true ↔
      ArcD (SafeOpenD S (ratLineD u)) (embedPointD a) (embedPointD b) := by
  have k := g.open_grid ((rat_positiveD u).mpr hu)
  rw [← shift_liftD] at k
  exact path_searchD complete k (fun x => open_testD g h x u) a b

/-- Reference implementation for small instances. Search the positive
candidates with the limiting test, then evaluate the closed test once.
An initial path query distinguishes the empty spectrum from a zero maximum. -/
def trialsD (V : CutsD Rat d) (f : VecD Rat d → Bool) (a b : VecD Rat d) :=
  let c := pinValueD V f a
  let e := pinValueD V f b
  (candidatesD V c e).eraseDups.filter (fun r => decide (0 < r ∧ r ≤ c ∧ r ≤ e))

def locateD (V : CutsD Rat d) (f : VecD Rat d → Bool) (a b : VecD Rat d) :=
  largestD (trialD false V f a b) (trialsD V f a b)

def solveD (V : CutsD Rat d) (f : VecD Rat d → Bool) (a b : VecD Rat d) :
    Option (Rat × Bool) :=
  if pathSearchD V f a b then
    let r := locateD V f a b
    some (r, trialD true V f a b r)
  else none

theorem locate_correctD (complete : CompleteD K) (dim : 0 < d) (box : BoxBoundD S)
    (g : OnGrid (embedCutsD V) S) (h : RealizesD f S)
    (start : ArcD S (embedPointD a) (embedPointD b)) :
    CriticalD S (embedPointD a) (embedPointD b) (ratLineD (locateD V f a b)) := by
  obtain ⟨r,m,c⟩ := computed_candidatesD complete dim box g h start
  let ans := locateD V f a b
  have sp : 0 ≤ ans ∧ (ans = 0 ∨ trialD false V f a b ans = true) ∧
      ∀ z ∈ trialsD V f a b, trialD false V f a b z = true → z ≤ ans :=
    largest_specD _ _
  have l (x : Rat) (hx : 0 < x) : trialD false V f a b x = true ↔ x ≤ r :=
    (trial_limitD complete g h _ _ hx).trans
      ((c.limit complete g box ((rat_positiveD x).mpr hx)).trans (rationalLineD.order _ _))
  have nr := (rat_nonnegD r).mp c.nonneg
  have upper : ans ≤ r := by
    by_cases pos : 0 < ans
    · exact (l ans pos).mp (by grind)
    grind
  have lower : r ≤ ans := by
    by_cases pos : 0 < r
    · obtain ⟨_,pc⟩ := clearance_existsD complete dim box (embedPointD a)
      obtain ⟨_,qe⟩ := clearance_existsD complete dim box (embedPointD b)
      have x := c.pin_bound pc
      have y := c.rev.pin_bound qe
      rw [← compute_clearanceD g h _ pc] at x
      rw [← compute_clearanceD g h _ qe] at y
      have ok : r ∈ trialsD V f a b := List.mem_filter.mpr
        ⟨List.mem_eraseDups.mpr m,decide_eq_true ⟨pos,(rationalLineD.order _ _).mp x,
          (rationalLineD.order _ _).mp y⟩⟩
      exact sp.2.2 r ok ((l r pos).mpr (by grind))
    grind
  rw [show locateD V f a b = r from (show ans = r by grind)]
  exact c

def AnswerSpecD (S : VecD K d → Prop) (p q : VecD K d) : Option (Rat × Bool) → Prop
  | none => ¬ ArcD S p q
  | some (r,attained) => CriticalD S p q (ratLineD r) ∧
      (attained = true ↔ ArcD (SafeMargin S (ratLineD r)) p q)

theorem solve_correctD (complete : CompleteD K) (dim : 0 < d) (box : BoxBoundD S)
    (g : OnGrid (embedCutsD V) S) (h : RealizesD f S) (a b : VecD Rat d) :
    AnswerSpecD S (embedPointD a) (embedPointD b) (solveD V f a b) := by
  unfold solveD
  split
  · rename_i yes
    have c := locate_correctD complete dim box g h ((path_searchD complete g h a b).mp yes)
    exact ⟨c,trial_closedD complete g h a b ((rat_nonnegD _).mp c.nonneg)⟩
  rename_i no
  exact fun k => no ((path_searchD complete g h a b).mpr k)

end RN
