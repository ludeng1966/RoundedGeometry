import GeometryCore.Arcs
open Lean.Grind Std
namespace RN
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
variable {d : Nat} {S : VecD K d → Prop} {e : K} {p q : VecD K d}
def ClosedBallD (z : VecD K d) (e : K) (y : VecD K d) :=
  ∀ i, z i - e ≤ y i ∧ y i ≤ z i + e
def SafeMargin (S : VecD K d → Prop) (e : K) (z : VecD K d) :=
  ∀ y, ClosedBallD z e y → S y

-- A downward-closed radius condition, locally uniform on a closed interval.
theorem compactMargin (complete : CompleteD K) (P : K → K → Prop)
    (down : ∀ t r s, s ≤ r → P t r → P t s) (a b : K) (ab : a ≤ b)
    (loc : ∀ t, a ≤ t → t ≤ b → ∃ δ r, 0 < δ ∧ 0 < r ∧
      ∀ u, a ≤ u → u ≤ b → t-δ < u → u < t+δ → P u r) :
    ∃ r, 0 < r ∧ ∀ u, a ≤ u → u ≤ b → P u r := by
  let A := fun x => a ≤ x ∧ x ≤ b ∧ ∃ r, 0 < r ∧ ∀ u, a ≤ u → u ≤ x → P u r
  have start : A a := by
    obtain ⟨δ,r,h,k,g⟩ := loc a (by grind) ab
    exact ⟨by grind,ab,r,k,fun u l m => g u l (by grind) (by grind) (by grind)⟩
  obtain ⟨c,ub,least⟩ := complete A ⟨a,start⟩ ⟨b,fun _ h => h.2.1⟩
  have ca := ub a start
  have cb := least b fun _ h => h.2.1
  obtain ⟨δ,r,h,k,g⟩ := loc c ca cb
  have near : ∃ x, A x ∧ c-δ < x := by
    apply Classical.byContradiction
    intro no
    have := least (c-δ) (by
      intro x hx
      by_cases l : c-δ < x
      · exact False.elim (no ⟨x,hx,l⟩)
      · grind)
    grind
  obtain ⟨x,⟨_,_,s,hs,m⟩,hx⟩ := near
  have small : ∃ v, 0 < v ∧ v ≤ s ∧ v ≤ r := by
    by_cases l : s ≤ r
    · exact ⟨s,hs,by grind,l⟩
    · exact ⟨r,k,by grind,by grind⟩
  obtain ⟨v,hv,vs,vr⟩ := small
  have cover (u) (l : a ≤ u) (t : u ≤ b) (z : u < c+δ) : P u v := by
    by_cases j : u ≤ x
    · exact down u s v vs (m u l j)
    · exact down u r v vr (g u l t (by grind) z)
  by_cases l : b < c+δ
  · exact ⟨v,hv,fun u hu ht => cover u hu ht (by grind)⟩
  have := ub (c+δ/2) ⟨by grind,by grind,v,hv,fun u hu ht => cover u hu (by grind) (by grind)⟩
  grind

def sliceMargin (p x : VecD K d) (e : K) (l : List (Fin d)) (r : K) (S : VecD K d → Prop) :=
  ∀ y, ClosedBallD p e y → (∀ i, i ∉ l → y i = x i) → ∀ w, BallD y r w → S w

theorem cubeMargin (complete : CompleteD K) (safe : SafeMargin (InteriorD S) e p)
    (l : List (Fin d)) (x : VecD K d) (hx : ClosedBallD p e x) :
    ∃ r, 0 < r ∧ sliceMargin p x e l r S := by
  induction l generalizing x with
  | nil =>
    obtain ⟨r,h,g⟩ := safe x hx
    refine ⟨r,h,fun y _ eq w hw => ?_⟩
    have E : y = x := funext fun i => eq i (by simp)
    subst y;exact g w hw
  | cons i l ih =>
    let put := fun (u : K) (j : Fin d) => if j = i then u else x j
    have mem (t) (a : p i-e ≤ t) (b : t ≤ p i+e) : ClosedBallD p e (put t) := by
      intro j
      unfold put;split
      · subst j;exact ⟨a,b⟩
      · exact hx j
    have uniform := compactMargin complete (fun t r => sliceMargin p (put t) e l r S)
      (fun _ _ _ le h y hy eq w hw => h y hy eq w (fun j => by have := hw j;grind))
      (p i-e) (p i+e) (by have := hx i;grind) (by
        intro t a b
        obtain ⟨r,hr,g⟩ := ih _ (mem t a b)
        refine ⟨r/2,r/2,by grind,by grind,?_⟩
        intro u _ _ lo hi y hy eq w hw
        let z := fun j => if j = i ∧ i ∉ l then t else y j
        apply g z
        · intro j;unfold z;split
          · rename_i he;rw [he.1];exact ⟨a,b⟩
          · exact hy j
        · intro j hj
          have := eq j hj
          unfold z put at *
          split <;> grind
        · intro j
          have H := hw j
          unfold z;split
          · rename_i he
            have E := eq i he.2
            simp only [put,ite_true] at E
            rw [he.1] at H ⊢
            grind
          · grind)
    obtain ⟨r,hr,g⟩ := uniform
    refine ⟨r,hr,fun y hy eq => g (y i) (hy i).1 (hy i).2 y hy ?_⟩
    intro j hj
    unfold put;split
    · subst j;rfl
    · exact eq j (by simp_all)

theorem expandMargin (complete : CompleteD K) (he : 0 ≤ e)
    (safe : SafeMargin (InteriorD S) e p) : ∃ r, 0 < r ∧ SafeMargin S (e+r) p := by
  obtain ⟨r,hr,g⟩ := cubeMargin complete safe (List.finRange d) p (fun i => by grind)
  refine ⟨r/2,by grind,fun w hw => ?_⟩
  classical
  let y := fun i => if w i < p i-e then p i-e else if p i+e < w i then p i+e else w i
  apply g y
  · intro i;unfold y;split <;> grind
  · simp
  · intro i;have := hw i;unfold y;split <;> grind

end RN
