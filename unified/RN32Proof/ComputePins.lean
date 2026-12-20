import RN32Proof.ThinSamples

open Lean.Grind Std
namespace RN
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
variable {d : Nat} {S : VecD K d → Prop} {p q : VecD K d}
variable {V : CutsD Rat d} {a b : VecD Rat d} {f : VecD Rat d → Bool} {u v : Rat}

def inTestD (closed : Bool) (a : VecD Rat d) (u : Rat) (y : VecD Rat d) : Bool :=
  if closed then decide (∀ i, a i-u ≤ y i ∧ y i ≤ a i+u)
  else decide (∀ i, a i-u < y i ∧ y i < a i+u)

def cubeTestD (closed : Bool) (V : CutsD Rat d) (f : VecD Rat d → Bool)
    (a : VecD Rat d) (u : Rat) : Bool :=
  (thinPointsD (windowD V a u)).all fun y => !inTestD closed a u y || f y

theorem open_testD (g : OnGrid (embedCutsD V) S) (h : RealizesD f S)
    (a : VecD Rat d) (u : Rat) :
    cubeTestD false V f a u = true ↔ SafeOpenD S (ratLineD u) (embedPointD a) := by
  simp only [cubeTestD,List.all_eq_true,inTestD,Bool.false_eq_true,ite_false,
    Bool.or_eq_true,Bool.not_eq_true',decide_eq_false_iff_not]
  constructor
  · intro k x hx
    obtain ⟨y,hy,c,o,_⟩ := window_sampleD V a u x
    exact g _ _ c.symm ((h y).mp ((k y hy).resolve_left (fun no => no (o hx))))
  intro k y _
  by_cases m : BallD a u y
  · exact .inr ((h y).mpr (k _ ((ball_liftD _ _ _).mpr m)))
  exact .inl m

theorem closed_testD (g : OnGrid (embedCutsD V) S) (h : RealizesD f S)
    (a : VecD Rat d) (u : Rat) :
    cubeTestD true V f a u = true ↔ SafeMargin S (ratLineD u) (embedPointD a) := by
  simp only [cubeTestD,List.all_eq_true,inTestD,ite_true,
    Bool.or_eq_true,Bool.not_eq_true',decide_eq_false_iff_not]
  constructor
  · intro k x hx
    obtain ⟨y,hy,c,_,o⟩ := window_sampleD V a u x
    exact g _ _ c.symm ((h y).mp ((k y hy).resolve_left (fun no => no (o hx))))
  intro k y _
  by_cases m : ClosedBallD a u y
  · exact .inr ((h y).mpr (k _ ((closed_liftD _ _ _).mpr m)))
  exact .inl m

def largestD (pass : Rat → Bool) : List Rat → Rat
  | [] => 0
  | x::xs =>
    let r := largestD pass xs
    if r < x ∧ pass x then x else r

theorem largest_specD (pass : Rat → Bool) (xs : List Rat) :
    0 ≤ largestD pass xs ∧
    (largestD pass xs = 0 ∨ pass (largestD pass xs) = true) ∧
    ∀ u ∈ xs, pass u = true → u ≤ largestD pass xs := by
  induction xs with
  | nil => simp [largestD]
  | cons x xs ih =>
    rw [largestD]
    dsimp only
    split
    · rename_i ux
      refine ⟨by grind,Or.inr ux.2,?_⟩
      intro u hu pu
      rcases List.mem_cons.mp hu with rfl|hu
      · grind
      have := ih.2.2 u hu pu
      grind
    refine ⟨ih.1,ih.2.1,?_⟩
    intro u hu pu
    rcases List.mem_cons.mp hu with rfl|hu
    · grind
    exact ih.2.2 u hu pu

/-- Compute a clearance by exact arithmetic on a finite list of offsets.
The zero default also handles unsafe pins. -/
def pinValueD (V : CutsD Rat d) (f : VecD Rat d → Bool) (a : VecD Rat d) :=
  largestD (cubeTestD false V f a) (offsetsD V a)

theorem offsets_liftD (V : CutsD Rat d) (a : VecD Rat d) :
    offsetsD (embedCutsD (K:=K) V) (embedPointD a) = (offsetsD V a).map ratLineD := by
  simp only [offsetsD,embedPointD,embedCutsD,List.map_cons,List.map_flatMap,
    List.map_append,List.map_map,Function.comp_def,rat_subD,rationalLineD.zero]

theorem rat_positiveD (u : Rat) : 0 < ratLineD (K:=K) u ↔ 0 < u := by
  have e := rat_ltD (K:=K) 0 u
  rwa [rationalLineD.zero] at e

theorem compute_clearanceD (g : OnGrid (embedCutsD V) S) (h : RealizesD f S)
    (a : VecD Rat d) {c : K} (cp : ClearanceD S (embedPointD a) c) :
    ratLineD (pinValueD V f a) = c := by
  have offsets := cp.offset g
  rw [offsets_liftD] at offsets
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp offsets
  let test := cubeTestD false V f a
  let best := pinValueD V f a
  have spec : 0 ≤ best ∧ (best = 0 ∨ test best = true) ∧
      ∀ x ∈ offsetsD V a, test x = true → x ≤ best := largest_specD _ _
  have cn := cp.1
  have lo : u ≤ best := by
    by_cases pos : 0 < u
    · exact spec.2.2 u hu ((open_testD g h a u).mpr
        ((cp.2 _ ((rat_positiveD u).mpr pos)).mpr (by grind)))
    grind
  have hi : ratLineD (K:=K) best ≤ ratLineD u := by
    by_cases pos : 0 < best
    · have ok : test best = true := by grind
      exact (cp.2 _ ((rat_positiveD best).mpr pos)).mp ((open_testD g h a best).mp ok)
    rw [show best = 0 by grind,rationalLineD.zero]
    exact cn
  have le := ((rationalLineD (K:=K)).order u best).mpr lo
  change ratLineD best = ratLineD u
  grind

end RN
