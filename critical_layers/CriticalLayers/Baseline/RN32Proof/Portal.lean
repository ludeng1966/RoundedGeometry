import RN32Proof.Face
open Lean.Grind Std
namespace RN
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K]
variable {d : Nat}

theorem portal_sideD (w : Int → K) (hw : ∀ a b, a < b → w a < w b) (x y : Seg)
    (hx : x.live) (hy : y.live) (eq : x.b+1 = y.a) :
    ∃ p r : K, 0 < r ∧ (w (2*x.a-1) ≤ p ∧ p ≤ w (2*x.b+1)) ∧
    (w (2*y.a-1) ≤ p ∧ p ≤ w (2*y.b+1)) ∧
    ∀ z, p-r < z → z < p+r → InAxis w x z ∨ InAxis w y z := by
  unfold Seg.live at hx hy
  have e : 2*y.a-1 = 2*x.b+1 := by omega
  let p := w (2*x.b+1)
  have l : w (2*x.a-1) < p := hw _ _ (by omega)
  have h : p < w (2*y.b+1) := hw _ _ (by omega)
  have g : ∃ r : K, 0 < r ∧ w (2*x.a-1) ≤ p-r ∧ p+r ≤ w (2*y.b+1) := by
    by_cases u : p-w (2*x.a-1) ≤ w (2*y.b+1)-p
    · exact ⟨p-w (2*x.a-1),by grind⟩
    · exact ⟨w (2*y.b+1)-p,by grind⟩
  obtain ⟨r,a,b,c⟩ := g
  refine ⟨p,r,a,by unfold p at *; grind,by rw [e]; unfold p at *; grind,?_⟩
  intro z u v
  have par : x.b%2 = 0 ∨ y.a%2 = 0 := by omega
  have left : w (2*x.a-1) < z := by grind
  have right : z < w (2*y.b+1) := by grind
  by_cases m : z < p
  · left; unfold InAxis; unfold p at m; grind
  by_cases n : p < z
  · right; unfold InAxis; rw [e]; unfold p at n; grind
  have eqp : z = w (2*x.b+1) := by change z = p; grind
  rcases par with par|par
  · left; unfold InAxis; grind
  · right; unfold InAxis; rw [e]; grind

theorem portal_axisD (w : Int → K) (hw : ∀ a b, a < b → w a < w b) (x y : Seg)
    (hx : x.live) (hy : y.live) (nearby : near x y) :
    ∃ p r : K, 0 < r ∧ (w (2*x.a-1) ≤ p ∧ p ≤ w (2*x.b+1)) ∧
    (w (2*y.a-1) ≤ p ∧ p ≤ w (2*y.b+1)) ∧
    ∀ z, p-r < z → z < p+r → (InAxis w x z ∨ InAxis w y z) ∧
      (overlap x y → InAxis w x z ∧ InAxis w y z) := by
  by_cases a : overlap x y = true
  · simp only [overlap,Bool.and_eq_true,decide_eq_true_eq,Seg.live] at a hx hy
    let k := 2*max x.a y.a
    let p := w k
    let l := w (k-1)
    let h := w (k+1)
    have lp : l < p := hw _ _ (by omega)
    have ph : p < h := hw _ _ (by omega)
    have le (i j : Int) (t : i ≤ j) : w i ≤ w j := by
      by_cases e : i = j
      · grind
      have := hw i j (by omega); grind
    have lx : w (2*x.a-1) ≤ l := le _ _ (by unfold k; omega)
    have ly : w (2*y.a-1) ≤ l := le _ _ (by unfold k; omega)
    have hx' : h ≤ w (2*x.b+1) := le _ _ (by unfold k; omega)
    have hy' : h ≤ w (2*y.b+1) := le _ _ (by unfold k; omega)
    have small : ∃ r : K, 0 < r ∧ l ≤ p-r ∧ p+r ≤ h := by
      by_cases e : p-l ≤ h-p
      · exact ⟨p-l,by grind⟩
      · exact ⟨h-p,by grind⟩
    obtain ⟨r,hr,u,v⟩ := small
    refine ⟨p,r,hr,by grind,by grind,?_⟩
    intro z c d
    have insideX : InAxis w x z := by unfold InAxis; grind
    have insideY : InAxis w y z := by unfold InAxis; grind
    exact ⟨.inl insideX,fun _ => ⟨insideX,insideY⟩⟩
  · have e : x.b+1 = y.a ∨ y.b+1 = x.a := by
      simp only [near,overlap,Bool.and_eq_true,decide_eq_true_eq] at nearby a; omega
    rcases e with e|e
    · obtain ⟨p,r,t,u,v,h⟩ := portal_sideD w hw x y hx hy e
      exact ⟨p,r,t,u,v,fun z m n => ⟨h z m n,fun e => False.elim (a e)⟩⟩
    · obtain ⟨p,r,t,u,v,h⟩ := portal_sideD w hw y x hy hx e
      exact ⟨p,r,t,v,u,fun z m n => ⟨(h z m n).symm,fun e => False.elim (a e)⟩⟩

theorem radius_reduceD {x y r t : K} (a : x-r < y ∧ y < x+r) (b : r ≤ t) :
    x-t < y ∧ y < x+t := by grind

theorem portal_ballD {w : Fin d → Int → K} (hw : IncreasingD w) {x y : Box d}
    (hx : liveND x) (hy : liveND y) (edge : touch true x y) :
    ∃ p, HullD w x p ∧ HullD w y p ∧ InteriorD (fun z => RealBox w x z ∨ RealBox w y z) p := by
  have e := (touch_spec _ _ _).mp edge
  change (∀ i, near (x i) (y i)) ∧ ∀ i j, ¬ overlap (x i) (y i) → ¬ overlap (x j) (y j) → i = j at e
  have g (i) := portal_axisD (w i) (hw i) _ _ (hx i) (hy i) (e.1 i)
  let p := fun i => Classical.choose (g i)
  let t := fun i => Classical.choose (Classical.choose_spec (g i))
  have a (i) := Classical.choose_spec (Classical.choose_spec (g i))
  obtain ⟨r,hr,v⟩ := finite_radius t (fun i => (a i).1)
  refine ⟨p,fun i => (a i).2.1,fun i => (a i).2.2.1,r,hr,?_⟩
  intro z h
  have u (i) : (InAxis (w i) (x i) (z i) ∨ InAxis (w i) (y i) (z i)) ∧
      (overlap (x i) (y i) → InAxis (w i) (x i) (z i) ∧ InAxis (w i) (y i) (z i)) := by
    apply (a i).2.2.2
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