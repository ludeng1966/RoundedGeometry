import CriticalLayers.GapRetraction
import CriticalLayers.Isometry

/-! Relative continuity of linear interpolation and gluing.
The joined homotopy uses [0,2], then is reparametrized to [0,1]. -/
open Lean.Grind Std RN Unified
namespace CriticalLayers
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
variable {d : Nat}
open Unified.Filtration
variable {S T U : VecD K d → Prop} {W : CutsD K d} {p q x y : VecD K d}
variable {a b r s t u v e : K} {c : VecD K d → K}

variable {F G : VecD K d → VecD K d} {H J : K → VecD K d → VecD K d}

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] in
theorem constant_line (x : VecD K d) (t : K) : affineD x x t = x := by
  funext i; unfold affineD; grind

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] in
theorem line_zero (x y : VecD K d) : affineD x y 0 = x := by
  funext i; unfold affineD; grind

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] in
theorem line_one (x y : VecD K d) : affineD x y 1 = y := by
  funext i; unfold affineD; grind

theorem line_joint (f : ContinuousD F) (g : ContinuousD G) :
    JointOn 0 1 S (fun t x => affineD (F x) (G x) t) := by
  intro u _ _ x _ r pos
  obtain ⟨a,ha,k⟩ := line_continuousD (F x) (G x) u (r/3) (by grind)
  obtain ⟨b,hb,l⟩ := f x (r/3) (by grind)
  obtain ⟨c,hc,h⟩ := g x (r/3) (by grind)
  obtain ⟨w,hw,_,_⟩ := small hb hc
  obtain ⟨e,he,_,_⟩ := small hw ha
  refine ⟨e,he,?_⟩
  intro v nv hv _ _ y _ near i
  have z := k v (by grind) (by grind) i
  have m := l y (fun j => by have := near j; grind) i
  have n := h y (fun j => by have := near j; grind) i
  have bound := affine_boundsD (x:=F y i-F x i) (y:=G y i-G x i)
    (a:= -(r/3)) (b:=r/3) nv hv (by grind) (by grind) (by grind) (by grind)
  have eq : F y i - F x i + v * (G y i - G x i - (F y i - F x i)) =
      affineD (F y) (G y) v i - affineD (F x) (G x) v i := by unfold affineD; grind
  rw [eq] at bound
  grind

open Classical in
noncomputable def splice (H J : K → VecD K d → VecD K d) (u : K) (x : VecD K d) :=
  if u ≤ 1 then H u x else J (u-1) x

theorem joint_splice (h : JointOn 0 1 S H) (j : JointOn 0 1 S J)
    (seam : ∀ x, S x → H 1 x = J 0 x) : JointOn 0 2 S (splice H J) := by
  intro u l k x m r pos
  by_cases left : u < 1
  · obtain ⟨a,ha,p⟩ := h u l (by grind) x m r pos
    obtain ⟨e,he,_,_⟩ := small ha (by grind : 0 < 1-u)
    refine ⟨e,he,?_⟩
    intro v lo _ _ _ y n near
    rw [splice,splice,ite_eq_left (by grind : u ≤ 1),ite_eq_left (by grind : v ≤ 1)]
    exact p v lo (by grind) (by grind) (by grind) y n (fun i => by have := near i; grind)
  by_cases right : 1 < u
  · obtain ⟨a,ha,p⟩ := j (u-1) (by grind) (by grind) x m r pos
    obtain ⟨e,he,_,_⟩ := small ha (by grind : 0 < u-1)
    refine ⟨e,he,?_⟩
    intro v _ _ _ _ y n near
    rw [splice,splice,ite_eq_right (by grind : ¬u ≤ 1),ite_eq_right (by grind : ¬v ≤ 1)]
    exact p _ (by grind) (by grind) (by grind) (by grind) y n (fun i => by have := near i; grind)
  have eq : u=1 := by grind
  subst u
  obtain ⟨a,ha,p⟩ := h 1 (by grind) (by grind) x m r pos
  obtain ⟨b,hb,q⟩ := j 0 (by grind) (by grind) x m r pos
  obtain ⟨e,he,_,_⟩ := small ha hb
  refine ⟨e,he,?_⟩
  intro v lo hi _ _ y n near
  rw [splice,splice,ite_eq_left (by grind : (1:K) ≤ 1)]
  split
  · exact p _ lo (by grind) (by grind) (by grind) y n (fun i => by have := near i; grind)
  rw [seam _ m]
  exact q _ (by grind) (by grind) (by grind) (by grind) y n (fun i => by have := near i; grind)

theorem double_time (h : JointOn 0 2 S H) : JointOn 0 1 S (fun u => H (2*u)) := by
  intro u l k x m r pos
  obtain ⟨e,he,p⟩ := h (2*u) (by grind) (by grind) x m r pos
  refine ⟨e/2,by grind,?_⟩
  intro v _ _ _ _ y n near
  exact p _ (by grind) (by grind) (by grind) (by grind) y n (fun i => by have := near i; grind)

noncomputable def twoLegs (F G : VecD K d → VecD K d) (u : K) :=
  splice (fun t x => affineD x (F x) t) (fun t x => affineD (F x) (G x) t) (2*u)

theorem two_leg_retraction (f : ContinuousD F) (g : ContinuousD G)
    (incl : ∀ x, T x → S x) (last : ∀ x, S x → T (G x))
    (fix : ∀ x, T x → F x = x ∧ G x = x)
    (one : ∀ x, S x → ∀ t, 0 ≤ t → t ≤ 1 → S (affineD x (F x) t))
    (two : ∀ x, S x → ∀ t, 0 ≤ t → t ≤ 1 → S (affineD (F x) (G x) t)) :
    Strong 0 1 S T (twoLegs F G) := by
  have cid : ContinuousD (id : VecD K d → VecD K d) := fun _ e he => ⟨e,he,fun _ a => a⟩
  refine ⟨by grind,incl,double_time (joint_splice (line_joint cid f) (line_joint f g)
    (fun x _ => by rw [line_one,line_zero])),?_,?_,?_,?_⟩
  · intro x _
    rw [twoLegs,splice,ite_eq_left (by grind : (2:K)*0 ≤ 1),show (2:K)*0=0 by grind,line_zero]
  · intro x m
    rw [twoLegs,splice,ite_eq_right (by grind : ¬(2:K)*1 ≤ 1),show (2:K)*1-1=1 by grind,line_one]
    exact last x m
  · intro t _ _ x m
    obtain ⟨u,v⟩ := fix x m
    simp only [twoLegs,splice,u,v,constant_line,ite_self]
  intro t _ _ x m
  unfold twoLegs splice
  split
  · exact one x m _ (by grind) (by grind)
  exact two x m _ (by grind) (by grind)

omit [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] in
theorem Strong.transport {C D : VecD K d → Prop} (h : Strong a b S C H)
    (a1 : Matches S T F G) (a2 : Matches C D F G) :
    Strong a b T D (fun t y => F (H t (G y))) := by
  have on {x} (m : T x) := (a1.symm.map _).mp m
  have on' {x} (m : D x) := (a2.symm.map _).mp m
  refine ⟨h.interval,?_,?_,?_,?_,?_,?_⟩
  · intro x m; exact (a1.symm.map x).mpr (h.sub _ (on' m))
  · intro t lo hi y m r pos
    obtain ⟨e,he,k⟩ := h.joint _ lo hi _ (on m) r pos
    exact ⟨e,he,fun u l b p q z n near =>
      (a1.opened ..).mpr (k u l b p q _ (on n) ((a1.symm.opened ..).mpr near))⟩
  · intro x m; rw [h.start _ (on m),a1.right]
  · intro x m; exact (a2.map _).mp (h.last _ (on m))
  · intro t l k y m; rw [h.fixed _ l k _ (on' m),a1.right]
  intro t l k y m; exact (a1.map _).mp (h.stay _ l k _ (on m))

end CriticalLayers
