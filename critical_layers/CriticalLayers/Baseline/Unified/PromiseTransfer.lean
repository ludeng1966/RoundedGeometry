import Unified.PromiseBypass

/-! Pushing an old path off the removed far rank. The proof works for
an arbitrary safe curve, and changes no y or z coordinate. -/
open Lean.Grind Std
namespace Unified
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
open RN Wiring Wiring.Frame Margin
namespace Rails
variable {f : Formula} {t : Nat} {e : K}

open Pillar
namespace Endpoint
attribute [local instance] Semiring.natCast Ring.intCast
variable {p q : Site} {k l x z : Int} {j : Nat} {v : Port} {b c : Bool}

variable {a w : VecD K 3}

open Classical in
noncomputable def push (j : Fin 3) (r : K) (a : VecD K 3) : VecD K 3 :=
  fun i => if i=j ∧ a i<r then r else a i

theorem push_cont (j : Fin 3) (r : K) : ContinuousD (push j r) := by
  intro a e h
  refine ⟨e,h,?_⟩
  intro w ball i
  have := ball i
  unfold push
  split <;> split <;> grind

theorem push_fix {j : Fin 3} {r : K} (h : r ≤ a j) : push j r a = a := by
  funext i
  unfold push
  split
  · rename_i t
    rw [t.1] at *
    grind
  rfl

theorem old_raw (o : original f K (shiftBy f) a) (l : L K f ≤ a 1) : Raw f a := by
  obtain ⟨p,h,m⟩ := o
  have e : edgeY K f ≤ a 0 := (m 0).1.1
  have g := gap_edge (K:=K) f
  have u := h
  rw [← old_exact] at u
  obtain ⟨box,w,t,y⟩ := u
  refine ⟨⟨⟨by grind,(m 0).1.2⟩,⟨l,(m 1).1.2⟩,(m 2).1⟩,p,?_,w,by simp [table,t],y⟩
  intro i
  have := all_finite box i
  exact ⟨⟨by omega,by omega⟩,(m i).2⟩

omit [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] in
theorem side_move {δ : K} {r : Int}
    (m : (cells f δ).Member p (triple (w 0) (a 1) (w 2)))
    (l : RealAxis.Slot δ (format f) (first f 1) (last f 1) (rank f r) (w 1)) :
    (cells f δ).Member ⟨p.k,r,p.z⟩ w := by
  have sy := m 0
  have sz := m 2
  refine each (P:=fun i => (cells f δ).slot ⟨p.k,r,p.z⟩ i (w i)) ?_ ?_ ?_
  · simpa [cells,coords,triple] using sy
  · simpa [cells,coords,triple] using l
  simpa [cells,coords,triple] using sz

theorem far_replace (o : original f K (shiftBy f) (triple (w 0) (a 1) (w 2)))
    (h : a 1 ≤ L K f+1) (l : L K f ≤ w 1) (u : w 1 ≤ L K f+2) : Raw f w := by
  obtain ⟨p,b,m⟩ := o
  have s : Cut f 1 (rank f p.x) (a 1) := m 1
  have q := far_push b (left_pair s h)
  have low : L K f - 2 ≤ w 1 := by grind
  have mov := side_move (a:=a) (w:=w) m (left_slot low u)
  exact old_raw ⟨_,q,mov⟩ l

theorem safe_push (s : SafeMargin (original f K (shiftBy f)) 1 a) :
    SafeMargin (Raw f) 1 (push 1 (L K f+1) a) := by
  by_cases stay : L K f+1 ≤ a 1
  · rw [push_fix stay]
    intro w h
    exact old_raw (s w h) (by have := h 1; grind)
  intro w h
  have y := h 0
  have x := h 1
  have z := h 2
  simp only [push,show (0:Fin 3) ≠ 1 by decide,show (2:Fin 3) ≠ 1 by decide,
    show a 1<L K f+1 by grind,false_and,ite_false,
    true_and,ite_true] at x y z
  have old : ClosedBallD a 1 (triple (w 0) (a 1) (w 2)) := by
    refine each (P:=fun i => a i-1 ≤ triple (w 0) (a 1) (w 2) i ∧
      triple (w 0) (a 1) (w 2) i ≤ a i+1) y ?_ z
    change a 1-1 ≤ a 1 ∧ a 1 ≤ a 1+1
    grind
  exact far_replace (a:=a) (w:=w) (s _ old) (by grind) (by grind) (by grind)

theorem closed_true (truth : Truth f) :
    ArcD (SafeMargin (Raw f) 1) (pin K f false) (pin K f true) := by
  have path := (at_threshold (K:=K) (t:=shiftBy f) truth).arc
  rw [unit_length,original_eq,shift_probe,shift_probe] at path
  change ArcD (SafeMargin (original f K (shiftBy f)) 1)
    (probePoint f (D K f) (tip f false)) (probePoint f (D K f) (tip f true)) at path
  rw [← old_point,← old_point] at path
  have via := path.image (push_cont 1 (L K f+1)) (fun _ t => safe_push t)
  rw [push_fix (origin_land (K:=K) f false).2.2.1,push_fix (origin_land (K:=K) f true).2.2.1] at via
  exact ((attachment f false).join via).join (attachment f true).rev


end Endpoint
end Rails
end Unified
