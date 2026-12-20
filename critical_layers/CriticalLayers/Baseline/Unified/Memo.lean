import RN32Proof.CachedSolve

/-! Precompute a finite coordinate family once. Its entries are used
inside face and cube predicates, often many times per search. -/
open Lean.Grind Std
namespace Unified
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
open RN
variable {d : Nat}


/-- Pass the cached lookup to a continuation. Making the *result* opaque
to the arity analysis prevents the array construction from being moved
under the lookup lambda by eta expansion. -/
@[noinline] def withMemo {X Y : Type} (v : VecD X d) (k : VecD X d → Y) : Y :=
  let a := Array.ofFn v
  k (fun i => a[i.val]'(by simp [a]))

theorem withMemo_eq {X Y : Type} (v : VecD X d) (k : VecD X d → Y) :
    withMemo v k = k v := by
  simp [withMemo]

def prepared (V : CutsD Rat d) (f : VecD Rat d → Bool) (a b : VecD Rat d) :=
  withMemo V fun W => withMemo a fun p => withMemo b fun q =>
    if pathSearchD W f p q then
      let bad := unsafeTableD W f
      let pin := fun x => largestD (tableTestD false W bad x) (offsetsD W x)
      let trial := fun closed u => withMemo (shiftedD W u) fun H =>
        pathSearchD H (fun x => tableTestD closed W bad x u) p q
      let c := pin p
      let e := pin q
      let xs := (candidatesD W c e).eraseDups.filter (fun r => decide (0 < r ∧ r ≤ c ∧ r ≤ e))
      let r := largestD (trial false) xs
      some (r,trial true r)
    else none

theorem prepared_eq (V : CutsD Rat d) (f : VecD Rat d → Bool) (a b : VecD Rat d) :
    prepared V f a b = cachedSolveD V f a b := by
  simp only [prepared,withMemo_eq,cachedSolveD]

end Unified
