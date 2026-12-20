import CriticalLayers.AdaptiveTheorem
import CriticalLayers.Isometry

/-! A geometric way to hide a finite choice in a family of congruent
spaces. There is one extra coordinate for each bit of an address.
Sign changes act on addresses, without changing the base coordinates. -/
open Lean.Grind Std RN Unified
namespace CriticalLayers.Profile.Orthant
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
variable {d k n : Nat}
variable {x y : VecD K (k+d)} {p q : VecD K d} {u v : VecD K k} {a r : K}


abbrev Address (k : Nat) := Fin k → Bool

def join {X : Type} (u : Fin k → X) (p : Fin d → X) : Fin (k+d) → X :=
  Fin.addCases (motive:=fun _ => X) u p

@[simp] theorem first_join {X : Type} (u : Fin k → X) (p : Fin d → X) (i : Fin k) :
    join u p (i.castAdd d) = u i := Fin.addCases_left _

@[simp] theorem last_join {X : Type} (u : Fin k → X) (p : Fin d → X) (i : Fin d) :
    join u p (i.natAdd k) = p i := Fin.addCases_right _

def tag (x : VecD K (k+d)) : VecD K k := fun i => x (i.castAdd d)
def point (x : VecD K (k+d)) : VecD K d := fun i => x (i.natAdd k)

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K] in
@[simp] theorem tag_join (u : VecD K k) (p : VecD K d) : tag (join u p) = u :=
  funext fun i => first_join u p i

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K] in
@[simp] theorem point_join (u : VecD K k) (p : VecD K d) : point (join u p) = p :=
  funext fun i => last_join u p i

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K] in
theorem join_parts (x : VecD K (k+d)) : join (tag x) (point x) = x := by
  funext i
  cases i using Fin.addCases
  · rw [first_join]; rfl
  · rw [last_join]; rfl

omit [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] [LT K] in
theorem cube_iff :
    ClosedBallD x r y ↔ ClosedBallD (tag x) r (tag y) ∧ ClosedBallD (point x) r (point y) := by
  refine ⟨fun z => ⟨fun i => z (i.castAdd d),fun i => z (i.natAdd k)⟩,?_⟩
  rintro ⟨l,h⟩ i
  cases i using Fin.addCases with
  | left j => exact l j
  | right j => exact h j

omit [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] [LE K] in
theorem open_iff :
    BallD x r y ↔ BallD (tag x) r (tag y) ∧ BallD (point x) r (point y) := by
  refine ⟨fun z => ⟨fun i => z (i.castAdd d),fun i => z (i.natAdd k)⟩,?_⟩
  rintro ⟨l,h⟩ i
  cases i using Fin.addCases with
  | left j => exact l j
  | right j => exact h j

def shift (b c : Address k) : Address k := fun i => b i ^^ c i

def flip (b : Address k) (u : VecD K k) : VecD K k :=
  fun i => if b i then -(u i) else u i

def reflect (b : Address k) (x : VecD K (k+d)) :=
  join (flip b (tag x)) (point x)

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] in
theorem twice (b : Address k) (x : VecD K (k+d)) :
    reflect b (reflect b x) = x := by
  have h (u : VecD K k) : flip b (flip b u) = u := by
    funext i
    simp only [flip]
    split <;> grind
  simp only [reflect,tag_join,point_join,h,join_parts]

theorem reflection (d : Nat) (b : Address k) :
    Isometry (reflect (K:=K) (d:=d) b) (reflect b) := by
  refine ⟨twice b,twice b,?_,?_⟩
  · intro x y r
    rw [cube_iff,cube_iff]
    simp only [reflect,tag_join,point_join]
    apply and_congr_left
    intro _
    apply forall_congr'
    intro i
    simp only [flip]
    split <;> grind
  intro x y r
  rw [open_iff,open_iff]
  simp only [reflect,tag_join,point_join]
  apply and_congr_left
  intro _
  apply forall_congr'
  intro i
  simp only [flip]
  split <;> grind

end CriticalLayers.Profile.Orthant
