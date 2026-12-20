import CriticalLayers.Isometry

/-! Finite component counts for a grid with arbitrary ordered-field
walls. This argument needs neither boundedness nor rational coordinates. -/
open Lean.Grind Std RN Unified Wiring Margin
namespace CriticalLayers
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
variable {d : Nat} {W : CutsD K d} {S : VecD K d → Prop} {X : Type}

theorem finite_tests (P : X → Prop) (ts : List (X → Prop)) :
    ∃ xs : List X, (∀ y ∈ xs, P y) ∧
      ∀ x, P x → ∃ y ∈ xs, ∀ f ∈ ts, (f x ↔ f y) := by
  classical
  induction ts generalizing P with
  | nil =>
    by_cases some : ∃ x, P x
    · obtain ⟨x,h⟩ := some
      exact ⟨[x],by simp [h],fun _ _ => ⟨x,by simp,by simp⟩⟩
    exact ⟨[],by simp,fun x h => (some ⟨x,h⟩).elim⟩
  | cons q ts ih =>
    obtain ⟨a,yes,t⟩ := ih (fun x => P x ∧ q x)
    obtain ⟨b,no,u⟩ := ih (fun x => P x ∧ ¬ q x)
    refine ⟨a++b,?_,?_⟩
    · intro y h
      exact (List.mem_append.mp h).elim (fun m => (yes y m).1) (fun m => (no y m).1)
    intro x px
    by_cases v : q x
    · obtain ⟨y,h,all⟩ := t x ⟨px,v⟩
      refine ⟨y,List.mem_append_left _ h,?_⟩
      intro f m
      rcases List.mem_cons.mp m with rfl|g
      · exact iff_of_true v (yes y h).2
      exact all _ g
    obtain ⟨y,h,all⟩ := u x ⟨px,v⟩
    refine ⟨y,List.mem_append_right _ h,?_⟩
    intro f m
    rcases List.mem_cons.mp m with rfl|g
    · exact iff_of_false v (no y h).2
    exact all _ g

omit [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K] in
theorem cell_samples (W : CutsD K d) (S : VecD K d → Prop) :
    ∃ xs : List (VecD K d), (∀ y ∈ xs, S y) ∧
      ∀ x, S x → ∃ y ∈ xs, SameCellD W x y := by
  let test := fun (i : Fin d) (w : K) =>
    [fun x : VecD K d => x i ≤ w,fun x : VecD K d => w ≤ x i]
  let ts := (List.finRange d).flatMap fun i => (W i).flatMap (test i)
  obtain ⟨xs,v,all⟩ := finite_tests S ts
  refine ⟨xs,v,?_⟩
  intro x h
  obtain ⟨y,m,p⟩ := all x h
  refine ⟨y,m,?_⟩
  intro i a ha
  have mem {f} (w : f ∈ test i a) : f ∈ ts :=
    List.mem_flatMap_of_mem (List.mem_finRange i) (List.mem_flatMap_of_mem ha w)
  exact ⟨p (fun z => z i ≤ a) (mem (by simp [test])),p (fun z => a ≤ z i) (mem (by simp [test]))⟩

theorem grid_count (complete : CompleteD K) (grid : OnGrid W S) : ∃ q, Components S q := by
  obtain ⟨xs,inS,cover⟩ := cell_samples W S
  let T := fun x => x ∈ xs
  have fin : FiniteOn T := ⟨xs,fun _ => id⟩
  have cl := componentClasses S
  have sub : Classes T (SameComponentD S) :=
    ⟨fun x h => cl.refl _ (inS x h),cl.flip,cl.trans⟩
  obtain ⟨L,v⟩ := fin.enumerate sub
  have base : Wiring.Count T (SameComponentD S) L.length := ⟨_,v,rfl⟩
  refine ⟨L.length,base.transport cl id inS (fun _ _ _ _ => Iff.rfl) ?_⟩
  intro x m
  obtain ⟨y,k,w⟩ := cover x m
  exact ⟨y,k,((PolyD.leg (grid.leg w.incident m (inS y k))).arc.same complete)⟩

theorem track_count (complete : CompleteD K) (grid : OnGrid W S)
    (mode : Quotients.Mode) {r : K} (nr : 0 ≤ r) : ∃ q, Components (mode.track S r) q :=
  grid_count complete (Quotients.Mode.grid grid mode nr)

end CriticalLayers
