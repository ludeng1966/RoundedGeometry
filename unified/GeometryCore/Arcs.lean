import GeometryCore.Paths

open Lean.Grind Std
namespace RN
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
variable {d : Nat} {S : VecD K d → Prop} {p q : VecD K d}

/-- An arbitrary continuous path, with the subspace topology on [0,1].
The ambient norm is the maximum norm. Values outside [0,1] are immaterial. -/
def ArcD (S : VecD K d → Prop) (p q : VecD K d) : Prop :=
  ∃ g : K → VecD K d, g 0 = p ∧ g 1 = q ∧
    (∀ t, 0 ≤ t → t ≤ 1 → S (g t)) ∧
    ∀ t, 0 ≤ t → t ≤ 1 → ∀ r : K, 0 < r →
      ∃ e : K, 0 < e ∧ ∀ u, 0 ≤ u → u ≤ 1 →
        t-e < u → u < t+e → BallD (g t) r (g u)

/-- There is a connected subset containing the pins. A locally constant
natural-valued function on that subset must be constant. -/
def SameComponentD (S : VecD K d → Prop) (p q : VecD K d) :=
  ∃ C : VecD K d → Prop, C p ∧ C q ∧ (∀ x, C x → S x) ∧
    ∀ x y, C x → C y → (metricD K d).component C x y

theorem ArcD.ends (h : ArcD S p q) : S p ∧ S q := by
  obtain ⟨g,rfl,rfl,s,_⟩ := h
  exact ⟨s 0 (by grind) (by grind),s 1 (by grind) (by grind)⟩

omit [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] in
theorem ArcD.mono {T : VecD K d → Prop} (a : ArcD S p q) (sub : ∀ x, S x → T x) :
    ArcD T p q := by
  obtain ⟨g,h,k,s,c⟩ := a
  exact ⟨g,h,k,fun t l u => sub _ (s t l u),c⟩

theorem ArcD.rev (a : ArcD S p q) : ArcD S q p := by
  obtain ⟨g,rfl,rfl,h,c⟩ := a
  refine ⟨fun t => g (1-t),congrArg g (show (1:K)-0 = 1 by grind),
    congrArg g (show (1:K)-1 = 0 by grind),fun t l u => h _ (by grind) (by grind),?_⟩
  intro t ht ut r hr
  obtain ⟨e,he,a⟩ := c (1-t) (by grind) (by grind) r hr
  exact ⟨e,he,fun w _ _ _ _ => a _ (by grind) (by grind) (by grind) (by grind)⟩

theorem ArcD.join {z : VecD K d} (a : ArcD S p q) (b : ArcD S q z) : ArcD S p z := by
  classical
  obtain ⟨g,rfl,rfl,h,c⟩ := a
  obtain ⟨f,seam,rfl,k,m⟩ := b
  let G := fun t : K => if 2*t ≤ 1 then g (2*t) else f (2*t-1)
  have lft (t : K) (t1 : 2*t ≤ 1) : G t = g (2*t) := ite_eq_left t1
  have rgt (t : K) (t1 : 1 ≤ 2*t) : G t = f (2*t-1) := by
    unfold G
    split
    · rw [show 2*t = 1 by grind,show (1:K)-1 = 0 by grind,seam]
    · rfl
  refine ⟨G,by rw [lft _ (by grind),show (2:K)*0 = 0 by grind],
    by rw [rgt _ (by grind),show (2:K)*1-1 = 1 by grind],?_,?_⟩
  · intro t ht ut
    by_cases s : 2*t ≤ 1
    · rw [lft t s]; exact h _ (by grind) s
    · rw [rgt t (by grind)]; exact k _ (by grind) (by grind)
  intro t ht ut r hr
  by_cases s : 2*t < 1
  · obtain ⟨δ,hδ,near⟩ := c (2*t) (by grind) (by grind) r hr
    obtain ⟨e,he,v⟩ : ∃ e : K, 0 < e ∧ 2*e ≤ δ ∧ 2*e ≤ 1-2*t := by
      by_cases x : δ ≤ 1-2*t
      · exact ⟨δ/2,by grind⟩
      · exact ⟨(1-2*t)/2,by grind⟩
    refine ⟨e,he,?_⟩
    intro w l u a b
    rw [lft t (by grind),lft w (by grind)]
    exact near _ (by grind) (by grind) (by grind) (by grind)
  by_cases y : 1 < 2*t
  · obtain ⟨δ,hδ,near⟩ := m (2*t-1) (by grind) (by grind) r hr
    obtain ⟨e,he,v⟩ : ∃ e : K, 0 < e ∧ 2*e ≤ δ ∧ 2*e ≤ 2*t-1 := by
      by_cases x : δ ≤ 2*t-1
      · exact ⟨δ/2,by grind⟩
      · exact ⟨(2*t-1)/2,by grind⟩
    refine ⟨e,he,?_⟩
    intro w l u a b
    rw [rgt t (by grind),rgt w (by grind)]
    exact near _ (by grind) (by grind) (by grind) (by grind)
  obtain ⟨δ,hδ,A⟩ := c (2*t) (by grind) (by grind) r hr
  obtain ⟨η,hη,B⟩ := m (2*t-1) (by grind) (by grind) r hr
  obtain ⟨e,he,v⟩ : ∃ e : K, 0 < e ∧ 2*e ≤ δ ∧ 2*e ≤ η := by
    by_cases x : δ ≤ η
    · exact ⟨δ/2,by grind⟩
    · exact ⟨η/2,by grind⟩
  refine ⟨e,he,?_⟩
  intro w l u a b
  by_cases test : 2*w ≤ 1
  · rw [lft t (by grind),lft w test]
    exact A _ (by grind) test (by grind) (by grind)
  · rw [rgt t (by grind),rgt w (by grind)]
    exact B _ (by grind) (by grind) (by grind) (by grind)

theorem PolyD.arc (h : PolyD S p q) : ArcD S p q := by
  induction h with
  | rev _ ih => exact ih.rev
  | join _ _ a b => exact a.join b
  | @leg x y g =>
    refine ⟨affineD x y,?_,?_,g,?_⟩
    · funext i; unfold affineD; grind
    · funext i; unfold affineD; grind
    intro t _ _ r hr
    obtain ⟨e,he,u⟩ := line_continuousD x y t r hr
    exact ⟨e,he,fun z _ _ => u z⟩

theorem ArcD.same (complete : CompleteD K) (h : ArcD S p q) : SameComponentD S p q := by
  obtain ⟨g,rfl,rfl,s,c⟩ := h
  let C := fun x => ∃ t, 0 ≤ t ∧ t ≤ 1 ∧ g t = x
  refine ⟨C,⟨0,by grind,by grind,rfl⟩,⟨1,by grind,by grind,rfl⟩,?_,?_⟩
  · rintro _ ⟨t,a,b,rfl⟩; exact s t a b
  rintro _ _ ⟨t,ht,ut,rfl⟩ ⟨u,hu,uu,rfl⟩ f hf
  have same (z : K) (lo : 0 ≤ z) (hi : z ≤ 1) : f (g 0) = f (g z) := by
    have valid (w : K) (l : 0 ≤ w) (k : w ≤ 1) : 0 ≤ w*z ∧ w*z ≤ 1 := by
      have a := OrderedRing.mul_nonneg l lo
      have b := OrderedRing.mul_nonneg (show 0 ≤ 1-w by grind) lo
      rw [subMulD, Semiring.one_mul] at b
      exact ⟨a,by grind⟩
    have eq := unit_constantD complete (fun w => f (g (w*z))) (by
      intro w l k
      have v := valid w l k
      obtain ⟨U,⟨r,hr,sub⟩,loc⟩ := hf _ ⟨_,v.1,v.2,rfl⟩
      obtain ⟨e,he,near⟩ := c _ v.1 v.2 r hr
      refine ⟨e,he,?_⟩
      intro j lj kj a b
      have wj := valid j lj kj
      have estimate (x y : K) (xy : x-e < y) : x*z-e < y*z := by
        have v' := OrderedRing.mul_nonneg (show 0 ≤ e by grind) (show 0 ≤ 1-z by grind)
        by_cases hz : z = 0
        · rw [hz]; grind
        have m' := OrderedRing.mul_pos (show 0 < y-x+e by grind) (show 0 < z by grind)
        rw [show (y-x+e)*z = y*z-x*z+e*z by grind] at m'
        rw [mulSubD,Semiring.mul_one] at v'
        grind
      exact loc _ (sub _ (near _ wj.1 wj.2 (estimate _ _ a)
        (by have := estimate j w (by grind); grind))) ⟨_,wj.1,wj.2,rfl⟩)
    rwa [show (0:K)*z = 0 by grind,Semiring.one_mul] at eq
  exact (same t ht ut).symm.trans (same u hu uu)

theorem SameComponentD.ends (h : SameComponentD S p q) : S p ∧ S q := by
  obtain ⟨_,a,b,c,_⟩ := h
  exact ⟨c _ a,c _ b⟩

theorem SameComponentD.colours (h : SameComponentD S p q) :
    (metricD K d).component S p q := by
  obtain ⟨C,a,b,sub,e⟩ := h
  intro f hf
  apply e p q a b f
  intro x hx
  obtain ⟨U,r,u⟩ := hf _ (sub _ hx)
  exact ⟨U,r,fun y hy cy => u y hy (sub _ cy)⟩

omit [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] in
theorem PolyD.point (h : S p) : PolyD S p p := by
  refine .leg ?_
  intro t _ _
  rwa [show affineD p p t = p by funext i; unfold affineD; grind]

variable {d : Nat} {S T : VecD K d → Prop} {x y z : VecD K d} {e r t : K} {σ : Bool}

theorem SameComponentD.flipped (h : SameComponentD S x y) : SameComponentD S y x := by
  obtain ⟨C,a,b,m,r⟩ := h
  exact ⟨C,b,a,m,r⟩

theorem SameComponentD.widen (h : SameComponentD S x y) (u : ∀ z, S z → T z) :
    SameComponentD T x y := by
  obtain ⟨C,a,b,m,r⟩ := h
  exact ⟨C,a,b,fun z v => u z (m z v),r⟩

theorem SameComponentD.trans (a : SameComponentD S x y) (b : SameComponentD S y z) :
    SameComponentD S x z := by
  obtain ⟨C,c,h,m,l⟩ := a
  obtain ⟨D,g,v,n,r⟩ := b
  refine ⟨fun x => C x ∨ D x,.inl c,.inr v,fun _ s => s.elim (m _) (n _),?_⟩
  intro u w hu hw F loc
  have one (t) (p : C t ∨ D t) : F t = F y := by
    rcases p with s|s
    · apply l t y s h F
      intro k ck
      obtain ⟨U,q,a⟩ := loc k (.inl ck)
      exact ⟨U,q,fun _ b j => a _ b (.inl j)⟩
    apply r t y s g F
    intro k dk
    obtain ⟨U,q,a⟩ := loc k (.inr dk)
    exact ⟨U,q,fun _ b j => a _ b (.inr j)⟩
  exact (one u hu).trans (one w hw).symm


end RN
