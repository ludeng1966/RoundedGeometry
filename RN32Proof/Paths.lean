import GeometryCore.Paths
import RN32Proof.Interior
open Lean.Grind Std
namespace RN
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K]
variable {d : Nat}
theorem path_componentD (complete : CompleteD K) {S : VecD K d → Prop} {x y : VecD K d}
    (p : PolyD S x y) : (metricD K d).component S x y := by
  intro f hf
  induction p with
  | rev _ ih => exact ih.symm
  | join _ _ a b => exact a.trans b
  | @leg a b g =>
    have h := unit_constantD complete (fun t => f (affineD a b t)) (by
      intro t lo hi
      obtain ⟨U,⟨r,hr,u⟩,v⟩ := hf _ (g t lo hi)
      obtain ⟨e,he,k⟩ := line_continuousD a b t r hr
      exact ⟨e,he,fun w m n x y => v _ (u _ (k _ x y)) (g _ m n)⟩)
    rw [show affineD a b 0 = a by funext i; unfold affineD; grind,
        show affineD a b 1 = b by funext i; unfold affineD; grind] at h
    exact h

theorem strict_legD {a b x y t : K} (hx : a ≤ x ∧ x ≤ b) (hy : a < y ∧ y < b)
    (ht : 0 < t) (hu : t ≤ 1) : a < x+t*(y-x) ∧ x+t*(y-x) < b := by
  have l := OrderedRing.mul_pos ht (show 0 < y-a by grind)
  have r := OrderedRing.mul_pos ht (show 0 < b-y by grind)
  have i := OrderedRing.mul_nonneg (show 0 ≤ 1-t by grind) (show 0 ≤ x-a by grind)
  have j := OrderedRing.mul_nonneg (show 0 ≤ 1-t by grind) (show 0 ≤ b-x by grind)
  rw [mulSubD] at l r
  rw [subMulD,Semiring.one_mul,mulSubD] at i j
  rw [mulSubD]; grind

def centerD (w : Fin d → Int → K) (b : Box d) : VecD K d := fun i => w i (2*(b i).a)

theorem to_centerD {w : Fin d → Int → K} (hw : IncreasingD w) {b : Box d} (hb : liveND b)
    {S : VecD K d → Prop} (incl : ∀ x, RealBox w b x → S x) {x : VecD K d}
    (sx : S x) (cx : (metricD K d).closure (RealBox w b) x) : PolyD S x (centerD w b) := by
  apply PolyD.leg
  intro t ht hu
  by_cases e : t = 0
  · rw [e,show affineD x (centerD w b) 0 = x by funext i; unfold affineD; grind]; exact sx
  apply incl
  intro i
  have h := (closureD hw hb x).mp cx i
  have a := hw i (2*(b i).a-1) (2*(b i).a) (by omega)
  have c := hw i (2*(b i).a) (2*(b i).b+1) (by have := hb i; unfold Seg.live at this; omega)
  have := strict_legD h ⟨a,c⟩ (show 0 < t by grind) hu
  unfold InAxis affineD centerD; grind

theorem closed_polyD (complete : CompleteD K) {w : Fin d → Int → K} (hw : IncreasingD w)
    (b : Nat → Box d) (n : Nat) (live : ∀ i, i < n → liveND (b i))
    {i j : Nat} (hi : i < n) (hj : j < n) {x y : VecD K d}
    (hx : RealBox w (b i) x) (hy : RealBox w (b j) y) :
    let S := Space.unionOf (fun k => RealBox w (b k)) n
    PolyD S x y ↔ Walk (fun u v => u < n ∧ v < n ∧ touch false (b u) (b v)) i j := by
  let B := fun k => RealBox w (b k)
  let T := metricD K d
  intro S
  have cl (u) (p) (h : B u p) : T.closure (B u) p := fun _ t => ⟨p,T.centre _ _ t,h⟩
  have leg (u) (hu : u < n) (p) (h : B u p) : PolyD S p (centerD w (b u)) :=
    to_centerD hw (live u hu) (fun z hz => ⟨u,hu,hz⟩) ⟨u,hu,h⟩ (cl u p h)
  have bridge (u v) (a : u < n) (c : v < n) (p) (g : B u p) (z : T.closure (B v) p) :
      PolyD S (centerD w (b u)) (centerD w (b v)) :=
    (leg u a p g).rev.join (to_centerD hw (live v c) (fun _ hz => ⟨v,c,hz⟩) ⟨u,a,g⟩ z)
  constructor
  · intro path
    have conn (u) (hu : u < n) (p q) (a : B u p) (c : B u q) : T.component (B u) p q :=
      path_componentD complete ((to_centerD hw (live u hu) (fun _ h => h) a (cl u p a)).join
        (to_centerD hw (live u hu) (fun _ h => h) c (cl u q c)).rev)
    have t := (T.component_iff B n conn hi hj hx hy).mp (path_componentD complete path)
    apply walk_imp t
    rintro u v ⟨a,c,p,g,z⟩
    exact .edge ⟨a,c,(OrthotopeContactD hw (live u a) (live v c)).mp (.inl ⟨p,g,z⟩)⟩
  · intro walk
    refine (leg i hi x hx).join (PolyD.join ?_ (leg j hj y hy).rev)
    clear hx hy
    induction walk with
    | refl u =>
      have a := live u hi
      have v : B u (centerD w (b u)) := by
        intro k
        have h := hw k (2*(b u k).a-1) (2*(b u k).a) (by omega)
        have g := hw k (2*(b u k).a) (2*(b u k).b+1) (by have := a k; unfold Seg.live at this; omega)
        unfold InAxis centerD; grind
      exact leg u hi _ v
    | edge e =>
      obtain ⟨a,c,t⟩ := e
      rcases (OrthotopeContactD hw (live _ a) (live _ c)).mpr t with ⟨p,g,z⟩|⟨p,g,z⟩
      · exact bridge _ _ a c p g z
      · exact (bridge _ _ c a p g z).rev
    | symm _ ih => exact (ih hj hi).rev
    | @trans u v z a _ ih jh =>
      have hv : v < n := by
        rcases support_walk a with e|⟨_,k,t|t⟩
        · exact e ▸ hi
        · exact t.1
        · exact t.2.1
      exact (ih hi hv).join (jh hv hj)
end RN
