import RN32Proof.PLOrder

open Lean.Grind Std
namespace RN.PL
variable {K I : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
variable {L : List I} {f g h : I → K} {x y : K}

/-- The unique increasing piecewise-affine map with the prescribed matched
cuts, unit slopes on the tails and no breakpoints beyond the input cuts.
Only used under Agree. -/
noncomputable def move (L : List I) (f g : I → K) (x : K) :=
  atKey g (Classical.choose (encode L f x))

theorem Agree.key (a : Agree L f g) {k : Key I K} (v : Valid L f k) :
    move L f g (atKey f k) = atKey g k :=
  a.unique (Classical.choose_spec (encode L f _)).1 v (Classical.choose_spec (encode L f _)).2

theorem Agree.cut (a : Agree L f g) (i : I) (hi : i ∈ L) : move L f g (f i) = g i :=
  a.key (k:=.hit i) hi

theorem Agree.le (a : Agree L f g) (x y : K) : move L f g x ≤ move L f g y ↔ x ≤ y := by
  obtain ⟨k,u,rfl⟩ := encode L f x
  obtain ⟨m,v,rfl⟩ := encode L f y
  rw [a.key u,a.key v]
  exact (a.order u v).symm

theorem Agree.lt (a : Agree L f g) (x y : K) : move L f g x < move L f g y ↔ x < y := by
  have := a.le y x
  grind

theorem Agree.comp (a : Agree L f g) (b : Agree L g h) (x : K) :
    move L g h (move L f g x) = move L f h x := by
  obtain ⟨k,u,rfl⟩ := encode L f x
  rw [a.key u,b.key (a.carry u),(a.trans b).key u]

theorem move_id (L : List I) (f : I → K) (x : K) : move L f f x = x :=
  (Classical.choose_spec (encode L f x)).2

theorem Agree.back (a : Agree L f g) (x : K) : move L g f (move L f g x) = x :=
  (a.comp a.symm x).trans (move_id L f x)

theorem Agree.control (a : Agree L f g) (x : K) {δ : K} (p : 0 ≤ δ)
    (dis : ∀ i ∈ L, f i-δ ≤ g i ∧ g i ≤ f i+δ) :
    x-δ ≤ move L f g x ∧ move L f g x ≤ x+δ := by
  obtain ⟨k,v,rfl⟩ := encode L f x
  rw [a.key v]
  cases k with
  | lone t => unfold atKey; grind
  | hit i => exact dis i v
  | left i t => have := dis _ v.1; unfold atKey; grind
  | right i t => have := dis _ v.1; unfold atKey; grind
  | gap i j t =>
    obtain ⟨hi,hj,_,l,u,_⟩ := v
    have := dis i hi
    have := dis j hj
    have b := affine_boundsD (x:=g i-f i) (y:=g j-f j)
      (a:= -δ) (b:=δ) (t:=t) (by grind) (by grind)
      (by grind) (by grind) (by grind) (by grind)
    rw [show g i-f i+t*(g j-f j-(g i-f i)) =
      (g i+t*(g j-g i))-(f i+t*(f j-f i)) by grind] at b
    unfold atKey; grind

theorem Agree.cont (a : Agree L f g) (x : K) (r : K) (hr : 0 < r) :
    ∃ e : K, 0 < e ∧ ∀ y, x-e < y → y < x+e →
      move L f g x-r < move L f g y ∧ move L f g y < move L f g x+r := by
  let l := move L g f (move L f g x-r)
  let u := move L g f (move L f g x+r)
  have lo : l < x := by
    have h := (a.symm.lt (move L f g x-r) (move L f g x)).mpr (by grind)
    rwa [a.back] at h
  have hi : x < u := by
    have h := (a.symm.lt (move L f g x) (move L f g x+r)).mpr (by grind)
    rwa [a.back] at h
  obtain ⟨e,he,left,right⟩ : ∃ e : K, 0 < e ∧ l ≤ x-e ∧ x+e ≤ u := by
    by_cases t : x-l ≤ u-x
    · exact ⟨x-l,by grind⟩
    · exact ⟨u-x,by grind⟩
  refine ⟨e,he,?_⟩
  intro y yl yu
  have A := (a.lt l y).mpr (by grind)
  have B := (a.lt y u).mpr (by grind)
  unfold l at A
  unfold u at B
  rw [a.symm.back] at A B
  exact ⟨A,B⟩

end RN.PL
