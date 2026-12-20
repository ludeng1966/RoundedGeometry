import CriticalLayers.Profile
import CriticalLayers.Interiors

/-! One bounded grid and one global field for all endpoint choices at
fixed numerical heights. Neither the cut list nor the scale uses B. -/
open Lean.Grind Std RN Unified
namespace CriticalLayers.Profile
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
variable {d n : Nat}
variable {H : Matrix K n} {B D : Bits n} {i j k : Fin n}
variable {u v r t a b : K} {x y z : VecD K (n+1)}


def cuts (H : Matrix K n) (a : K) : CutsD K (n+1) := fun _ =>
  [-(4*a),4*a,0,a] ++ (Station.pairs (List.finRange n) (List.finRange n)).flatMap
    (fun p => [H p.1 p.2,-(H p.1 p.2),2*a+H p.1 p.2])

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] in
theorem recorded (H : Matrix K n) (a : K) (v : Fin (n+1)) (i j : Fin n)
    (m : u ∈ [H i j,-(H i j),2*a+H i j]) : u ∈ cuts H a v :=
  List.mem_append_right _ (List.mem_flatMap_of_mem
    (Station.mem_pairs.mpr ⟨List.mem_finRange _,List.mem_finRange _⟩) m)

theorem copy_upper {m : Bool} (h : within a m u)
    (z : (u ≤ a ↔ v ≤ a) ∧ (a ≤ u ↔ a ≤ v)) : within a m v := by
  unfold within at *
  grind

theorem grid (H : Matrix K n) (a : K) (B : Bits n) : OnGrid (cuts H a) (space H a B) := by
  intro x y same h
  have above (i : Fin n) (n0 : 0 ≤ y i.succ) : 0 ≤ x i.succ :=
    (same i.succ 0 (by simp [cuts])).2.mpr n0
  obtain ⟨box,⟨i,hi⟩,self,pairs⟩ := h
  refine ⟨fun v => ⟨(same v (-(4*a)) (by simp [cuts])).2.mp (box v).1,
    (same v (4*a) (by simp [cuts])).1.mp (box v).2⟩,⟨i,?_⟩,?_,?_⟩
  · have := (same i.succ a (by simp [cuts])).1
    grind
  · intro j pos
    exact copy_upper (self j (above j pos)) (same 0 _ (recorded _ _ _ j j (by simp)))
  intro j k ne pj pk
  obtain ⟨l,u⟩ := pairs j k ne (above _ pj) (above _ pk)
  exact ⟨(same 0 _ (recorded _ _ _ j k (by simp))).2.mp l,
    copy_upper u (same 0 _ (recorded _ _ _ j k (by simp)))⟩

theorem move_up (a : K) (x : VecD K (n+1)) (pos : 0 < a) :
    BallD x a (lift (x 0 + a/2) (fun i : Fin n => x i.succ)) := by
  intro v
  cases v using Fin.cases with
  | zero => rw [lift_zero]; grind
  | succ i => rw [lift_succ]; grind

theorem transfer (h : InteriorD (space H a B) x) : space H a D x := by
  have inS := interior_in h
  obtain ⟨u,pos,f⟩ := h
  obtain ⟨_,_,rooms,lanes⟩ := f _ (move_up u x pos)
  simp only [lift_zero,lift_succ] at rooms lanes
  refine ⟨inS.1,inS.2.1,?_,?_⟩
  · intro i k
    have := (rooms i k).le
    exact .inl (by grind)
  intro i j ne m n0
  have := (lanes i j ne m n0).2.le
  exact ⟨(inS.2.2.2 i j ne m n0).1,.inl (by grind)⟩

theorem common (H : Matrix K n) (a : K) (B D : Bits n) :
    InteriorD (space H a B) = InteriorD (space H a D) :=
  same_interior (fun _ => transfer) (fun _ => transfer)

theorem common_field (complete : CompleteD K) (H : Matrix K n) (a : K) :
    ∃ c, ∀ B, FieldOf (space H a B) c := by
  let z : Bits n := fun _ _ => false
  obtain ⟨c,f⟩ := field_exists complete (by omega) (bounded H a z)
  exact ⟨c,fun B => transfer_field f (common H a z B)⟩

end CriticalLayers.Profile
