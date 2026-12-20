import RN32Proof.EndpointSolver
import RN32Proof.CacheTest
import RN32Proof.Bottleneck
open Lean.Grind Std
namespace RN
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
variable {d : Nat} {S : VecD K d → Prop} {p q : VecD K d}
variable {V : CutsD Rat d} {a b : VecD Rat d} {f : VecD Rat d → Bool} {u v : Rat}

/-- Use the unsafe table for the pins, every trial, and the last closed
query. All three applications share the same finite product table. -/
def cachedSolveD (V : CutsD Rat d) (f : VecD Rat d → Bool) (a b : VecD Rat d) :
    Option (Rat × Bool) :=
  if pathSearchD V f a b then
    let bad := unsafeTableD V f
    let pin := fun x => largestD (tableTestD false V bad x) (offsetsD V x)
    let trial := fun closed u => pathSearchD (shiftedD V u) (fun x => tableTestD closed V bad x u) a b
    let c := pin a
    let e := pin b
    let xs := (candidatesD V c e).eraseDups.filter (fun r => decide (0 < r ∧ r ≤ c ∧ r ≤ e))
    let r := largestD (trial false) xs
    some (r,trial true r)
  else none

theorem cached_eqD (g : OnGrid (embedCutsD V) S) (h : RealizesD f S) (a b : VecD Rat d) :
    cachedSolveD V f a b = solveD V f a b := by
  have t (o x) : tableTestD o V (unsafeTableD V f) x = cubeTestD o V f x :=
    funext fun _ => table_eqD g h o _ _
  simp only [cachedSolveD,t,solveD,locateD,trialD,trialsD,pinValueD]
  rfl

/-- A single specification for all three possible outputs. In particular a
failed parse, an empty spectrum, and a singleton at zero remain distinct. -/
def reportsD (out : Option (Rat × Bool)) (s : K) :=
  match out with
  | none => False
  | some (r,t) => 0 ≤ s ∧ (s < ratLineD r ∨ s = ratLineD r ∧ t=true)

theorem AnswerSpecD.spectrum {out : Option (Rat × Bool)} (g : AnswerSpecD S p q out) (s : K) :
    (0 ≤ s ∧ ArcD (SafeMargin S s) p q) ↔ reportsD out s := by
  cases out with
  | none =>
    change ¬ ArcD S p q at g
    refine ⟨fun h => False.elim (g ?_),fun h => False.elim h⟩
    have w := h.2.down h.1
    rwa [safe_zeroD] at w
  | some v =>
    obtain ⟨r,t⟩ := v
    change CriticalD S p q (ratLineD r) ∧ _ at g
    constructor
    · rintro ⟨n,k⟩
      have x := g.1.upper s n k
      by_cases a : s = ratLineD r
      · subst s; exact ⟨n,.inr ⟨rfl,g.2.mpr k⟩⟩
      exact ⟨n,.inl (by grind)⟩
    rintro ⟨n,l|⟨rfl,c⟩⟩
    · exact ⟨n,g.1.below _ n l⟩
    exact ⟨n,g.2.mp c⟩

end RN
