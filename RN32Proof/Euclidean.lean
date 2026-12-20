import GeometryCore.Paths
import RN32Proof.Amalg
open Lean.Grind Std
namespace RN
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K]
variable {d : Nat}
def InAxis (w : Int → K) (s : Seg) (t : K) :=
  w (2*s.a-1) ≤ t ∧ t ≤ w (2*s.b+1) ∧
  (t = w (2*s.a-1) → s.a%2 = 0) ∧ (t = w (2*s.b+1) → s.b%2 = 0)
def RealBox (w : Fin d → Int → K) (x : Box d) (p : VecD K d) :=
  ∀ i, InAxis (w i) (x i) (p i)
def IncreasingD (w : Fin d → Int → K) := ∀ i a b, a < b → w i a < w i b

theorem axis_dense {a b x r : K} (ab : a < b) (ax : a ≤ x) (xb : x ≤ b) (hr : 0 < r) :
    ∃ y, a < y ∧ y < b ∧ x-r < y ∧ y < x+r := by
  by_cases l : x = a
  · by_cases u : b < x+r
    · exact ⟨(a+b)/2,by grind⟩
    · exact ⟨(x+(x+r))/2,by grind⟩
  by_cases u : x = b
  · by_cases v : x-r < a
    · exact ⟨(a+b)/2,by grind⟩
    · exact ⟨(x+(x-r))/2,by grind⟩
  exact ⟨x,by grind⟩

theorem closureD {w : Fin d → Int → K} (hw : IncreasingD w) {x : Box d}
    (hx : liveND x) (p : VecD K d) :
    (metricD K d).closure (RealBox w x) p ↔
    ∀ i, w i (2*(x i).a-1) ≤ p i ∧ p i ≤ w i (2*(x i).b+1) := by
  constructor
  · intro h i
    have get (r : K) (t : 0 < r) : ∃ y, BallD p r y ∧ RealBox w x y :=
      h _ ⟨r,t,fun _ a => a⟩
    constructor
    · apply Classical.byContradiction; intro e
      obtain ⟨y,a,b⟩ := get (w i (2*(x i).a-1)-p i) (by grind)
      have := a i; have := (b i).1; grind
    · apply Classical.byContradiction; intro e
      obtain ⟨y,a,b⟩ := get (p i-w i (2*(x i).b+1)) (by grind)
      have := a i; have := (b i).2.1; grind
  · rintro h U ⟨r,t,u⟩
    have e (i : Fin d) := axis_dense (hw i (2*(x i).a-1) (2*(x i).b+1)
      (by have := hx i; unfold Seg.live at this; omega)) (h i).1 (h i).2 t
    let y := fun i => Classical.choose (e i)
    have v (i) := Classical.choose_spec (e i)
    refine ⟨y,u y (fun i => (v i).2.2),?_⟩
    intro i
    have a := v i
    unfold InAxis y; grind

theorem axis_directD {w : Int → K} (hw : ∀ a b, a < b → w a < w b)
    (x y : Seg) (hx : x.live) (hy : y.live) :
    (∃ z, InAxis w x z ∧ w (2*y.a-1) ≤ z ∧ z ≤ w (2*y.b+1)) ↔ owns x y := by
  have le (a b) : w a ≤ w b ↔ a ≤ b := by
    constructor
    · intro e; by_cases t : b < a
      · have := hw b a t; grind
      · omega
    · intro e; by_cases t : a = b
      · grind
      · have := hw a b (by omega); grind
  have eq (a b) : w a = w b ↔ a = b := by
    have := le a b; have := le b a; grind
  constructor
  · rintro ⟨z,⟨a,b,c,d'⟩,u,v⟩
    have h := (le (2*x.a-1) (2*y.b+1)).mp (by grind)
    have k := (le (2*y.a-1) (2*x.b+1)).mp (by grind)
    have t : 2*x.a-1 = 2*y.b+1 → x.a%2 = 0 := by intro e; apply c; grind
    have s : 2*y.a-1 = 2*x.b+1 → x.b%2 = 0 := by intro e; apply d'; grind
    simp only [owns,overlap,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq]
    omega
  · intro h
    obtain ⟨z,a,b⟩ := (axis_vote x y hx hy).mpr h
    exact ⟨w z,by simp only [InAxis,le,eq]; unfold body hull at *; omega⟩

theorem directedD {w : Fin d → Int → K} (hw : IncreasingD w) {x y : Box d}
    (hx : liveND x) (hy : liveND y) :
    (∃ p, RealBox w x p ∧ (metricD K d).closure (RealBox w y) p) ↔ ∀ i, owns (x i) (y i) := by
  simp only [closureD hw hy]
  constructor
  · rintro ⟨p,a,b⟩ i
    exact (axis_directD (hw i) _ _ (hx i) (hy i)).mp ⟨_,a i,b i⟩
  · intro h
    have u (i) := (axis_directD (hw i) _ _ (hx i) (hy i)).mpr (h i)
    exact ⟨_,fun i => (Classical.choose_spec (u i)).1,fun i => (Classical.choose_spec (u i)).2⟩

theorem OrthotopeContactD {w : Fin d → Int → K} (hw : IncreasingD w) {x y : Box d}
    (hx : liveND x) (hy : liveND y) :
    ((∃ p, RealBox w x p ∧ (metricD K d).closure (RealBox w y) p) ∨
     (∃ p, RealBox w y p ∧ (metricD K d).closure (RealBox w x) p)) ↔ touch false x y := by
  rw [directedD hw hx hy,directedD hw hy hx,touch_spec]; rfl
end RN
