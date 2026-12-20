import RN32Proof.QuotientD
open Lean.Grind Std
namespace RN
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K]
variable {d : Nat} {A : Nat → Prop} {b : Nat → Box d} {w : Fin d → Int → K}
def BetweenD (x y z : K) := (x ≤ z ∧ z ≤ y) ∨ (y ≤ z ∧ z ≤ x)
def RectD (C : VecD K d → Prop) :=
  ∀ x y, C x → C y → ∀ z, SegmentD x y z → C z
def AnchorD (w : Fin d → Int → K) (x : Box d) (o : Bool) (p : VecD K d) :=
  if o then CoreD w x p else RealBox w x p
def CutDomainD (C : VecD K d → Prop) (A : Nat → Prop) (w : Fin d → Int → K)
    (b : Nat → Box d) (o : Bool) (x : VecD K d) := C x ∧ DomainD A w b o x

theorem between_lineD (x y t : K) (ht : 0 ≤ t) (hu : t ≤ 1) : BetweenD x y (x+t*(y-x)) := by
  by_cases h : x ≤ y
  · have a := OrderedRing.mul_nonneg ht (show 0 ≤ y-x by grind)
    have c := OrderedRing.mul_nonneg (show 0 ≤ 1-t by grind) (show 0 ≤ y-x by grind)
    rw [subMulD,Semiring.one_mul] at c; left; grind
  · have a := OrderedRing.mul_nonneg ht (show 0 ≤ x-y by grind)
    have c := OrderedRing.mul_nonneg (show 0 ≤ 1-t by grind) (show 0 ≤ x-y by grind)
    rw [subMulD,Semiring.one_mul] at c
    rw [show y-x = -(x-y) by grind,Ring.mul_neg]; right; grind

theorem axis_mixD {a b x y t : K} (hx : a ≤ x ∧ x ≤ b) (hy : a ≤ y ∧ y ≤ b)
    (ht : 0 < t) (hu : t ≤ 1) :
    let z := x+t*(y-x)
    a ≤ z ∧ z ≤ b ∧ (z = a → y = a) ∧ (z = b → y = b) := by
  have v := between_lineD x y t (by grind) hu
  have l : a < y → a < x+t*(y-x) := by
    intro h
    have m := OrderedRing.mul_pos ht (show 0 < y-a by grind)
    have n := OrderedRing.mul_nonneg (show 0 ≤ 1-t by grind) (show 0 ≤ x-a by grind)
    rw [mulSubD] at m; rw [subMulD,Semiring.one_mul,mulSubD] at n
    rw [mulSubD]; grind
  have r : y < b → x+t*(y-x) < b := by
    intro h
    have m := OrderedRing.mul_pos ht (show 0 < b-y by grind)
    have n := OrderedRing.mul_nonneg (show 0 ≤ 1-t by grind) (show 0 ≤ b-x by grind)
    rw [mulSubD] at m; rw [subMulD,Semiring.one_mul,mulSubD] at n
    rw [mulSubD]; grind
  unfold BetweenD at v; dsimp; grind

theorem anchor_inD {C : VecD K d → Prop} {i : Nat} (ai : A i) {o : Bool}
    {p : VecD K d} (cp : C p) (h : AnchorD w (b i) o p) :
    CutDomainD C A w b o p ∧ RealBox w (b i) p := by
  cases o
  · exact ⟨⟨cp,⟨i,ai,h⟩⟩,h⟩
  · exact ⟨⟨cp,domain_coreD true ai h⟩,core_bodyD h⟩

theorem clipped_legD {C : VecD K d → Prop} (rect : RectD C) {i : Nat} (ai : A i)
    {o : Bool} {x y : VecD K d} (sx : CutDomainD C A w b o x) (hx : HullD w (b i) x)
    (cy : C y) (hy : AnchorD w (b i) o y) : PolyD (CutDomainD C A w b o) x y := by
  apply PolyD.leg
  intro t ht hu
  by_cases e : t = 0
  · rw [e,show affineD x y 0 = x by funext i; unfold affineD; grind]; exact sx
  have pos : 0 < t := by grind
  refine (anchor_inD ai (rect x y sx.1 cy _ (fun k => between_lineD (x k) (y k) t ht hu)) ?_).1
  cases o
  · change RealBox w (b i) y at hy
    change RealBox w (b i) (affineD x y t)
    intro j
    have v := hy j
    obtain ⟨a,c,g,h⟩ := axis_mixD (hx j) ⟨v.1,v.2.1⟩ pos hu
    exact ⟨a,c,fun u => v.2.2.1 (g u),fun u => v.2.2.2 (h u)⟩
  · change CoreD w (b i) y at hy
    exact fun j => strict_legD (hx j) (hy j) pos hu

theorem medianD (x y p : K) : ∃ z, BetweenD x y z ∧ BetweenD x p z ∧ BetweenD y p z := by
  by_cases a : BetweenD x y p
  · exact ⟨p,a,by unfold BetweenD; grind⟩
  by_cases h : BetweenD x p y
  · exact ⟨y,by unfold BetweenD at *; grind⟩
  exact ⟨x,by unfold BetweenD at *; grind⟩

theorem preserve_axisD {w : Int → K} {x : Seg} {a p z : K}
    (ha : InAxis w x a) (hp : InAxis w x p) (hz : BetweenD a p z) : InAxis w x z := by
  unfold InAxis BetweenD at *; grind

theorem clipped_contactD {C : VecD K d → Prop} (rect : RectD C)
    {x y : Box d} {a c p : VecD K d} (ca : C a) (cc : C c)
    (ax : RealBox w x a) (cy : RealBox w y c)
    (hx : RealBox w x p) (hy : HullD w y p) :
    ∃ z, C z ∧ RealBox w x z ∧ HullD w y z := by
  let z := fun i => Classical.choose (medianD (a i) (c i) (p i))
  have h (i) := Classical.choose_spec (medianD (a i) (c i) (p i))
  refine ⟨z,rect _ _ ca cc z (fun i => (h i).1),
    fun i => preserve_axisD (ax i) (hx i) (h i).2.1,?_⟩
  intro i
  have u := cy i; have v := hy i; have g : BetweenD (c i) (p i) (z i) := (h i).2.2
  unfold BetweenD at g; unfold InAxis at u; grind

theorem clip_portal_axisD (w : Int → K) (hw : ∀ a b, a < b → w a < w b) (x y : Seg)
    (hx : x.live) (hy : y.live) (nearby : near x y) {a c : K}
    (ax : w (2*x.a-1) < a ∧ a < w (2*x.b+1)) (cy : w (2*y.a-1) < c ∧ c < w (2*y.b+1)) :
    ∃ p r : K, BetweenD a c p ∧ 0 < r ∧ (w (2*x.a-1) ≤ p ∧ p ≤ w (2*x.b+1)) ∧
    (w (2*y.a-1) ≤ p ∧ p ≤ w (2*y.b+1)) ∧
    ∀ z, p-r < z → z < p+r → (InAxis w x z ∨ InAxis w y z) ∧
      (overlap x y → InAxis w x z ∧ InAxis w y z) := by
  obtain ⟨p,r,hr,u,v,h⟩ := portal_axisD w hw x y hx hy nearby
  by_cases m : BetweenD a c p
  · exact ⟨p,r,m,hr,u,v,h⟩
  obtain ⟨z,g,i,j⟩ := medianD a c p
  have ne : z ≠ p := by intro e; exact m (e ▸ g)
  have X : w (2*x.a-1) < z ∧ z < w (2*x.b+1) := by unfold BetweenD at i; grind
  have Y : w (2*y.a-1) < z ∧ z < w (2*y.b+1) := by unfold BetweenD at j; grind
  have rad (a b : K) (lo : a < z) (hi : z < b) :
      ∃ t : K, 0 < t ∧ a ≤ z-t ∧ z+t ≤ b := by
    by_cases l : z-a ≤ b-z
    · exact ⟨z-a,by grind⟩
    · exact ⟨b-z,by grind⟩
  obtain ⟨s,hs,sx,sy⟩ := rad _ _ X.1 X.2
  obtain ⟨t,ht,tx,ty⟩ := rad _ _ Y.1 Y.2
  have small : ∃ e : K, 0 < e ∧ e ≤ s ∧ e ≤ t := by
    by_cases a : s ≤ t
    · exact ⟨s,by grind⟩
    · exact ⟨t,by grind⟩
  obtain ⟨e,he,es,et⟩ := small
  refine ⟨z,e,g,he,by grind,by grind,?_⟩
  intro q l r
  have xb : InAxis w x q := by unfold InAxis; grind
  have yb : InAxis w y q := by unfold InAxis; grind
  exact ⟨.inl xb,fun _ => ⟨xb,yb⟩⟩

theorem clipped_portalD {w : Fin d → Int → K} (hw : IncreasingD w) {x y : Box d}
    (hx : liveND x) (hy : liveND y) (edge : touch true x y)
    {C : VecD K d → Prop} (rect : RectD C) {a c : VecD K d} (ca : C a) (cc : C c)
    (ax : CoreD w x a) (cy : CoreD w y c) :
    ∃ p, C p ∧ HullD w x p ∧ HullD w y p ∧ InteriorD (fun z => RealBox w x z ∨ RealBox w y z) p := by
  have e := (touch_spec _ _ _).mp edge
  change (∀ i, near (x i) (y i)) ∧ ∀ i j, ¬ overlap (x i) (y i) → ¬ overlap (x j) (y j) → i = j at e
  have g (i) := clip_portal_axisD (w i) (hw i) _ _ (hx i) (hy i) (e.1 i) (ax i) (cy i)
  let p := fun i => Classical.choose (g i)
  let t := fun i => Classical.choose (Classical.choose_spec (g i))
  have a (i) := Classical.choose_spec (Classical.choose_spec (g i))
  obtain ⟨r,hr,v⟩ := finite_radius t (fun i => (a i).2.1)
  refine ⟨p,rect _ _ ca cc p (fun i => (a i).1),fun i => (a i).2.2.1,fun i => (a i).2.2.2.1,r,hr,?_⟩
  intro z h
  have u (i) : (InAxis (w i) (x i) (z i) ∨ InAxis (w i) (y i) (z i)) ∧
      (overlap (x i) (y i) → InAxis (w i) (x i) (z i) ∧ InAxis (w i) (y i) (z i)) := by
    apply (a i).2.2.2.2
    · exact (radius_reduceD (h i) (v i)).1
    · exact (radius_reduceD (h i) (v i)).2
  by_cases b : RealBox w x z
  · exact .inl b
  right
  intro j
  apply Classical.byContradiction
  intro bad
  have n : ¬ overlap (x j) (y j) := fun m => bad ((u j).2 m).2
  apply b
  intro i
  by_cases m : overlap (x i) (y i) = true
  · exact ((u i).2 m).1
  · rw [e.2 i j m n]; exact (u j).1.resolve_right bad
end RN
