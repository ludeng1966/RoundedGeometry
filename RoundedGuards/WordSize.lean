import GenerateWords
namespace Wiring.Frame
open Pillar
variable {f : Formula} {i j e : Nat} {a b k x y z m n : Int}
variable {r s d : Int} {p : Site} {b' : Bridge} {q : Post} {v : Port} {plus : Bool} {t' : Rule} {w : Word}

private theorem flat_bound {α β : Type} (L : List α) (g : α → List β) (n : Nat)
    (h : ∀ a, (g a).length ≤ n) : (L.flatMap g).length ≤ L.length*n := by
  induction L with
  | nil => simp
  | cons a L ih =>
    have := h a
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

theorem cut_length (a : Int) (I : Interval) : (cut a I).length ≤ 2 := by
  unfold cut; split
  · simp
  split <;> split <;> simp

theorem split_length (I : Interval) (ys : List Int) : (splitAtMarks I ys).length ≤ 2^ys.length := by
  induction ys generalizing I with
  | nil => simp [splitAtMarks]
  | cons a L ih =>
    rw [splitAtMarks,List.length_cons,Nat.pow_succ,Nat.mul_comm]
    exact Nat.le_trans (flat_bound _ _ _ ih) (Nat.mul_le_mul_right _ (cut_length a I))

theorem emit_length (f : Formula) (d : Int) (u : Rule) : (emit f d u).length ≤ 4 := by
  cases u with
  | edge b =>
    rw [emit,List.length_map]
    apply Nat.le_trans (split_length _ _)
    rw [List.length_map]
    cases b with
    | wire j g => simp only [rowTests]; split <;> simp
    | lane c i => simp [rowTests]; split <;> simp
    | top | bottom => simp [rowTests]
  | tower | pad | fill => simp [emit]

theorem draft_length (f : Formula) : (draft f).length ≤ 23*f.n+20*f.m+56 := by
  have g := flat_bound (List.range (f.n+1)) levelRules 7 (fun _ => by simp [levelRules])
  have h := flat_bound (List.range f.m) clauseRules 12 (fun _ => by simp [clauseRules])
  simp only [draft,List.length_append,List.length_cons,List.length_nil,List.length_map,
    intList,List.length_range,H,bottom] at *
  omega

/-- An explicit linear bound on the number of emitted words. This is
a size statement, with no running-time model built into the proof. -/
theorem words_length (f : Formula) (plus : Bool) (d : Int) :
    (words f plus d).length ≤ 92*f.n+80*f.m+224 := by
  have l : (rules f plus).length ≤ (draft f).length := List.length_filter_le _ _
  have := draft_length f
  apply Nat.le_trans (flat_bound _ _ 4 (emit_length f d))
  omega

theorem parallel_length (f : Formula) : (parallelCopy f).length ≤ 184*f.n+160*f.m+448 := by
  have := words_length f false 0
  have := words_length f true (shift f)
  rw [parallelCopy,List.length_append]
  omega

end Wiring.Frame
