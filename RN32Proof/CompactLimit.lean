import GeometryCore.Arcs
import RN32Proof.Endpoint

open Lean.Grind Std
namespace RN
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
variable {d : Nat} {S : VecD K d → Prop} {p q : VecD K d}

/-- The hypotheses in this file do not impose a grid on the safe set. -/
def InsideBoxD (a b x : VecD K d) := ∀ i, a i ≤ x i ∧ x i ≤ b i
def BoxBoundD (S : VecD K d → Prop) := ∃ a b, ∀ x, S x → InsideBoxD a b x

private def SliceD (a b x : VecD K d) (l : List (Fin d)) (r : K)
    (P : VecD K d → K → Prop) :=
  ∀ y, InsideBoxD a b y → (∀ i, i ∉ l → y i = x i) → P y r

/-- A uniform scale on a compact box. The scale can shrink when the centre
moves. Induct over the free coordinates, using only order completeness. -/
theorem compactBoxD (complete : CompleteD K) (a b x : VecD K d)
    (hx : InsideBoxD a b x) (P : VecD K d → K → Prop)
    (down : ∀ z r s, s ≤ r → P z r → P z s)
    (near : ∀ z r, 0 < r → P z r → ∀ y, BallD z (r/2) y → P y (r/2))
    (existsR : ∀ z, InsideBoxD a b z → ∃ r, 0 < r ∧ P z r) :
    ∃ r, 0 < r ∧ ∀ y, InsideBoxD a b y → P y r := by
  have aux (l : List (Fin d)) (w : VecD K d) (hw : InsideBoxD a b w) :
      ∃ r, 0 < r ∧ SliceD a b w l r P := by
    induction l generalizing w with
    | nil =>
      obtain ⟨r,h,g⟩ := existsR _ hw
      refine ⟨r,h,fun y _ eq => ?_⟩
      rwa [show y = w from funext fun i => eq i (by simp)]
    | cons i l ih =>
      let put := fun (u : K) (j : Fin d) => if j = i then u else w j
      have mem (t) (lo : a i ≤ t) (hi : t ≤ b i) : InsideBoxD a b (put t) := by
        intro j
        unfold put; split
        · subst j; exact ⟨lo,hi⟩
        · exact hw j
      obtain ⟨r,hr,g⟩ := compactMargin complete (fun t r => SliceD a b (put t) l r P)
        (fun _ _ _ le h y hy eq => down y _ _ le (h y hy eq))
        (a i) (b i) (by have := hw i; grind) (by
          intro t lo hi
          obtain ⟨u,hu,k⟩ := ih _ (mem t lo hi)
          refine ⟨u/2,u/2,by grind,by grind,?_⟩
          intro v _ _ left right y hy eq
          let z := fun j => if j = i ∧ i ∉ l then t else y j
          apply near z u hu
          · apply k z
            · intro j; unfold z; split
              · rename_i he; rw [he.1]; exact ⟨lo,hi⟩
              · exact hy j
            · intro j hj
              have := eq j hj
              unfold z put at *
              split <;> grind
          · intro j
            unfold z; split
            · rename_i he
              have E := eq i he.2
              simp only [put,ite_true] at E
              rw [he.1]
              grind
            · grind)
      refine ⟨r,hr,fun y hy eq => g (y i) (hy i).1 (hy i).2 y hy ?_⟩
      intro j hj
      unfold put; split
      · subst j; rfl
      · exact eq j (by simp_all)
  obtain ⟨r,hr,h⟩ := aux (List.finRange d) x hx
  exact ⟨r,hr,fun y hy => h y hy (by simp)⟩

/-- All points approximable arbitrarily closely in arbitrarily late slices.
The slices are nested as the positive tolerance e decreases. -/
def ClusterD (A : K → VecD K d → Prop) (x : VecD K d) :=
  ∀ e : K, 0 < e → ∃ y, A e y ∧ BallD x e y

variable {A : K → VecD K d → Prop}

def NestedD (A : K → VecD K d → Prop) := ∀ e t, e ≤ t → ∀ x, A e x → A t x

theorem cluster_closedD (nest : NestedD A) {x : VecD K d} (miss : ¬ ClusterD A x) :
    ∃ e : K, 0 < e ∧ ∀ y, BallD x e y → ¬ ClusterD A y := by
  apply Classical.byContradiction
  intro no
  apply miss
  intro e he
  obtain ⟨z,hz,cz⟩ : ∃ z, BallD x (e/2) z ∧ ClusterD A z := by
    apply Classical.byContradiction
    intro h
    exact no ⟨e/2,by grind,fun y hy cy => h ⟨y,hy,cy⟩⟩
  obtain ⟨y,ay,near⟩ := cz (e/2) (by grind)
  exact ⟨y,nest _ _ (by grind) _ ay,fun i => by have := hz i; have := near i; grind⟩

/-- Stabilization in any open tube about the cluster set. -/
theorem cluster_tubeD (complete : CompleteD K) (nest : NestedD A)
    (a b x : VecD K d) (hx : InsideBoxD a b x)
    (box : ∀ e y, A e y → InsideBoxD a b y)
    (ρ : K) (hρ : 0 < ρ) :
    ∃ e, 0 < e ∧ ∀ y, A e y → ∃ z, ClusterD A z ∧ BallD y ρ z := by
  let P := fun y r => ∀ v, BallD y r v → A r v →
    ∃ z, ClusterD A z ∧ BallD v ρ z
  obtain ⟨e,he,h⟩ := compactBoxD complete a b x hx P
    (fun _ _ _ le h v hv av => h v (fun i => by have := hv i; grind) (nest _ _ le _ av))
    (fun _ _ hr h _ near v hv av =>
      h v (fun i => by have := near i; have := hv i; grind) (nest _ _ (by grind) _ av))
    (by
      intro y _
      by_cases cy : ClusterD A y
      · exact ⟨ρ,hρ,fun _ hv _ => ⟨y,cy,fun i => by have := hv i; grind⟩⟩
      apply Classical.byContradiction
      intro fail
      apply cy
      intro r hr
      apply Classical.byContradiction
      intro miss
      exact fail ⟨r,hr,fun v hv av => False.elim (miss ⟨v,av,hv⟩)⟩)
  exact ⟨e,he,fun y ay => h _ (box e y ay) y (fun i => by grind) ay⟩

theorem cluster_colorD (complete : CompleteD K) (nest : NestedD A)
    (a b x : VecD K d) (hx : InsideBoxD a b x)
    (f : VecD K d → Nat) (hf : (metricD K d).localColor (ClusterD A) f) :
    ∃ r, 0 < r ∧ ∀ y, InsideBoxD a b y →
      ∀ z w, BallD y r z → BallD y r w → ClusterD A z → ClusterD A w → f z = f w := by
  apply compactBoxD complete a b x hx
    (fun y r => ∀ z w, BallD y r z → BallD y r w →
      ClusterD A z → ClusterD A w → f z = f w)
  · exact fun _ _ _ _ h z w p q => h z w (fun i => by have := p i; grind)
      (fun i => by have := q i; grind)
  · exact fun _ _ _ h _ near z w p q => h z w
      (fun i => by have := near i; have := p i; grind)
      (fun i => by have := near i; have := q i; grind)
  intro y _
  by_cases cy : ClusterD A y
  · obtain ⟨U,⟨r,hr,sub⟩,loc⟩ := hf _ cy
    exact ⟨r,hr,fun z w hz hw cz cw =>
      (loc z (sub z hz) cz).trans (loc w (sub w hw) cw).symm⟩
  obtain ⟨r,hr,miss⟩ := cluster_closedD nest cy
  exact ⟨r,hr,fun z _ hz _ cz _ => False.elim (miss z hz cz)⟩

/-- A compactness lemma for bounded nested families. Neither closedness of
the approximating slices nor a parametrization with controlled speed is needed. -/
theorem cluster_connectedD (complete : CompleteD K) (nest : NestedD A)
    (box : ∃ a b, ∀ e y, A e y → InsideBoxD a b y)
    (conn : ∀ e, 0 < e → ∀ x y, A e x → A e y → (metricD K d).component (A e) x y)
    (cp : ClusterD A p) (cq : ClusterD A q) : (metricD K d).component (ClusterD A) p q := by
  classical
  intro f hf
  obtain ⟨a,b,sub⟩ := box
  obtain ⟨y,ay,_⟩ := cp 1 (by grind)
  obtain ⟨r,hr,col⟩ := cluster_colorD complete nest a b y (sub _ _ ay) f hf
  obtain ⟨e,he,close⟩ := cluster_tubeD complete nest a b y (sub _ _ ay) sub (r/3) (by grind)
  let pick (x : VecD K d) := if h : A e x then Classical.choose (close x h) else x
  have prop (x) (h : A e x) : ClusterD A (pick x) ∧ BallD x (r/3) (pick x) := by
    unfold pick; rw [dite_eq_left h]; exact Classical.choose_spec (close x h)
  have hc : (metricD K d).localColor (A e) (fun x => f (pick x)) := by
    intro x ax
    refine ⟨BallD x (r/3),⟨r/3,by grind,fun _ h => h⟩,?_⟩
    intro z near az
    exact col x (sub _ _ ax) _ _
      (fun i => by have := (prop _ az).2 i; have := near i; grind)
      (fun i => by have := (prop _ ax).2 i; grind) (prop _ az).1 (prop _ ax).1
  have approx (x : VecD K d) (cx : ClusterD A x) : ∃ z, A e z ∧ f x = f (pick z) := by
    obtain ⟨u,hu,ue,ur⟩ : ∃ u, 0 < u ∧ u ≤ e ∧ u ≤ r := by
      by_cases t : e ≤ r
      · exact ⟨e,by grind⟩
      · exact ⟨r,by grind⟩
    obtain ⟨z,hz,n⟩ := cx u hu
    have az := nest u e ue z hz
    exact ⟨z,az,col z (sub _ _ az) _ _ (fun i => by have := n i; grind)
      (fun i => by have := (prop _ az).2 i; grind) cx (prop _ az).1⟩
  obtain ⟨v,hv,vp⟩ := approx p cp
  obtain ⟨w,hw,wq⟩ := approx q cq
  exact vp.trans ((conn e he v w hv hw _ hc).trans wq.symm)

/-- The connected components themselves can vary with the radius. -/
def LowerPathsD (S : VecD K d → Prop) (p q : VecD K d) (r : K) :=
  ∀ s, 0 ≤ s → s < r → ArcD (SafeMargin S s) p q

/-- The load-bearing implication of the limit theorem. It applies to every
bounded safe set, even if it is neither closed nor a union of finitely many cells. -/
theorem lower_to_connectedD (complete : CompleteD K) (box : BoxBoundD S)
    {r : K} (pos : 0 < r) (below : LowerPathsD S p q r) :
    SameComponentD (SafeOpenD S r) p q := by
  obtain ⟨a,b,sub⟩ := box
  let B := fun e x => ∃ s, 0 ≤ s ∧ s < r ∧ r-e < s ∧
    SameComponentD (SafeMargin S s) p x
  have nest : NestedD B := by
    rintro e t h x ⟨s,l,u,m,c⟩
    exact ⟨s,l,u,by grind,c⟩
  have bound (e) (x) (h : B e x) : InsideBoxD a b x := by
    obtain ⟨s,l,_,_,c⟩ := h
    exact sub _ (c.ends.2 x (fun i => by grind))
  have col (e) (x) (h : B e x) : (metricD K d).component (B e) p x := by
    obtain ⟨s,l,u,m,C,hp,hx,k,c⟩ := h
    have g : SameComponentD (B e) p x := ⟨C,hp,hx,fun _ hC =>
      ⟨s,l,u,m,C,hp,hC,k,c⟩,c⟩
    exact g.colours
  have both (e) (he : 0 < e) : B e p ∧ B e q := by
    obtain ⟨s,l,u,m⟩ : ∃ s, 0 ≤ s ∧ s < r ∧ r-e < s := by
      by_cases w : r < e
      · exact ⟨0,by grind⟩
      · exact ⟨r-e/2,by grind⟩
    have k := (below s l u).same complete
    exact ⟨⟨s,l,u,m,(PolyD.point k.ends.1).arc.same complete⟩,⟨s,l,u,m,k⟩⟩
  refine ⟨ClusterD B,fun e he => ⟨p,(both e he).1,fun i => by grind⟩,
    fun e he => ⟨q,(both e he).2,fun i => by grind⟩,?_,?_⟩
  · intro x cx
    apply (safe_open_iff_lower (S:=S) (z:=x) pos).mpr
    intro t ht lt y hy
    obtain ⟨z,⟨s,_,_,m,c⟩,hz⟩ := cx ((r-t)/2) (by grind)
    exact c.ends.2 y (fun i => by have := hy i; have := hz i; grind)
  exact fun _ _ => cluster_connectedD complete nest ⟨a,b,bound⟩
    (fun e _ x y hx hy f hf => (col e x hx f hf).symm.trans (col e y hy f hf))

/-- Uniform thickening for arbitrary continuous paths, preserving the
original parametrization. This part does not need a finite grid either. -/
theorem thicken_continuousD (complete : CompleteD K) {e : K} (he : 0 ≤ e)
    (g : K → VecD K d)
    (safe : ∀ t, 0 ≤ t → t ≤ 1 → SafeMargin (InteriorD S) e (g t))
    (cont : ∀ t, 0 ≤ t → t ≤ 1 → ∀ r : K, 0 < r →
      ∃ δ : K, 0 < δ ∧ ∀ u, 0 ≤ u → u ≤ 1 →
        t-δ < u → u < t+δ → BallD (g t) r (g u)) :
    ∃ s, e < s ∧ ∀ t, 0 ≤ t → t ≤ 1 → SafeMargin S s (g t) := by
  obtain ⟨r,hr,k⟩ := compactMargin complete (fun t v => SafeMargin S (e+v) (g t))
    (fun _ _ _ _ h w hw => h w fun i => by have := hw i; grind)
    0 1 (by grind) (by
      intro t lo hi
      obtain ⟨s,hs,k⟩ := expandMargin complete he (safe t lo hi)
      obtain ⟨δ,hδ,c⟩ := cont t lo hi (s/2) (by grind)
      refine ⟨δ,s/2,hδ,by grind,?_⟩
      intro u a b left right w hw
      exact k w (fun i => by have := c u a b left right i; have := hw i; grind))
  exact ⟨e+r,by grind,k⟩

theorem arc_thickening_iffD (complete : CompleteD K) {e : K} (he : 0 ≤ e) :
    ArcD (SafeMargin (InteriorD S) e) p q ↔ ∃ s, e < s ∧ ArcD (SafeMargin S s) p q := by
  constructor
  · rintro ⟨g,h,j,k,c⟩
    obtain ⟨s,hs,w⟩ := thicken_continuousD complete he g k c
    exact ⟨s,hs,g,h,j,w,c⟩
  rintro ⟨s,hs,w⟩
  exact w.mono fun _ h y hy => ⟨s-e,by grind,fun z hz => h z
    (fun i => by have := hy i; have := hz i; grind)⟩

end RN
