import RowsTheorems
namespace Wiring.Rows
variable {f : Spec} {w c i : Nat}

def budget (I : Interval) : List Int → Nat
  | [] => 0
  | x::xs => (if I.lo ≤ x ∧ x ≤ I.hi then 1 else 0) + budget I xs
theorem budget_le (I : Interval) (L : List Int) : budget I L ≤ L.length := by
  induction L with
  | nil => simp [budget]
  | cons x xs ih => rw [budget,List.length_cons]; split <;> omega

theorem divide_budget (I : Interval) (x : Int) (L : List Int) (a : I.lo ≤ x ∧ x ≤ I.hi) :
    budget ⟨I.lo,x-1⟩ L + budget ⟨x+1,I.hi⟩ L ≤ budget I L := by
  induction L with
  | nil => simp [budget]
  | cons y ys ih =>
    simp only [budget]
    split <;> split <;> split <;> omega

theorem split_linear (I : Interval) (L : List Int) :
    (splitAtMarks I L).length ≤ L.length+1 := by
  suffices h : (splitAtMarks I L).length ≤ budget I L+1 by have := budget_le I L; omega
  induction L generalizing I with
  | nil => simp [splitAtMarks,budget]
  | cons x xs ih =>
    rw [splitAtMarks,budget,cut]
    have := ih ⟨I.lo,x-1⟩; have := ih ⟨x+1,I.hi⟩; have := ih I
    split
    · simp; split <;> omega
    rename_i h
    have := divide_budget I x xs (by omega)
    rw [ite_eq_left (by omega : I.lo ≤ x ∧ x ≤ I.hi)]
    split <;> split <;> simp <;> omega

theorem pad_size (f : Spec) (v : Nat) (u : v ≤ f.m) :
    (rods f v).length = if v=0 ∨ v=f.m then f.d-1 else 2*f.d-1 := by
  have m := f.blocks; have d := f.lanes
  have s := stride_pos f
  have lo := base_mono f (Nat.zero_le v); rw [base_zero] at lo
  have le := base_mono f u; rw [base_last] at le
  have first : v=0 ∨ stride f ≤ base f v := by
    by_cases e : v=0
    · exact .inl e
    have := base_step f (show 0 < v by omega); rw [base_zero] at this; omega
  have last : v=f.m ∨ base f v+stride f ≤ J f+2 := by
    by_cases e : v=f.m
    · exact .inl e
    have := base_step f (show v < f.m by omega); rw [base_last] at this; omega
  have ev : startRow f v % 2 = 0 := by
    have := base_even f v
    unfold startRow stride; omega
  have size : (stopRow f v - startRow f v + 1).toNat =
      2 * (if v=0 ∨ v=f.m then f.d-1 else 2*f.d-1) + 1 := by
    unfold startRow stopRow
    have j := base_step f (show 0 < f.m from m)
    rw [base_zero,base_last] at j
    split
    · rename_i t; rcases t with e|e
      · rw [e,base_zero]; unfold stride at *; omega
      rw [e,base_last]; unfold stride at *; omega
    unfold stride at *; omega
  have odd (n : Nat) : (((List.range (2*n+1)).map fun i : Nat => startRow f v + (i:Int)).filter
      (fun r => r%2 == 1)).length = n := by
    induction n with
    | zero => simp [ev]
    | succ n ih =>
      rw [show 2*(n+1)+1=2*n+1+1+1 by omega,List.range_succ,List.range_succ,
        List.map_append,List.map_append,List.filter_append,List.filter_append,
        List.length_append,List.length_append,ih]
      simp only [List.map_cons,List.map_nil,List.filter_cons,List.filter_nil,beq_iff_eq]
      split <;> split <;> simp <;> omega
  rw [rods,List.length_map,pads,intList,size,odd]

theorem words_bound (f : Spec) (h : ∀ c, c < f.m → ∀ i, i < f.d → (f.cuts c i).length ≤ w) :
    (words f).length ≤ f.m * (f.d*(w+1)) + (2*f.d-1)*(f.m-1) + 2*(f.d-1) + f.b := by
  have l : ((List.range f.m).flatMap fun c => (List.range f.d).flatMap (emitLane f c)).length
      ≤ f.m * (f.d*(w+1)) := by
    simp only [List.length_flatMap]
    apply total_le
    intro c a; apply total_le; intro i b
    rw [emitLane,List.length_map]
    have t := split_linear (wide f) ((f.cuts c i).map (mark f))
    rw [List.length_map] at t
    have := h c a i b; omega
  have p : (pillars f).length = f.b := by
    have := f.terms
    rcases (show f.b=0 ∨ f.b=1 ∨ f.b=2 by omega) with h|h|h <;> simp [pillars,h]
  have r : ((List.range (f.m+1)).flatMap (rods f)).length ≤
      (2*f.d-1)*(f.m-1) + 2*(f.d-1) := by
    have b := f.blocks
    have mid : total (f.m-1) (fun i => (rods f i.succ).length) ≤ (f.m-1)*(2*f.d-1) :=
      total_le (by intro i a; rw [pad_size _ _ (by omega)]; split <;> omega)
    rw [List.range_succ,List.flatMap_append,List.length_append,
      show List.range f.m = 0 :: (List.range (f.m-1)).map Nat.succ by
        rw [← List.range_succ_eq_map,Nat.sub_add_cancel b],
      List.flatMap_cons,List.length_append,pad_size _ 0 (by omega)]
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,
      pad_size _ f.m (Nat.le_refl _),List.length_flatMap,List.map_map,Function.comp_def,
      true_or,or_true,↓reduceIte]
    unfold total at mid; rw [Nat.mul_comm (2*f.d-1)]; omega
  rw [words,List.length_append,List.length_append,p]
  omega

theorem parallel_size (h : Parallel f w) :
    (words f).length ≤ f.d*(w+1) + 2*(f.d-1) := by
  have b := words_bound (w:=w) f (by
    intro c a i d; rw [show c=0 by have := h.1; omega]; exact h.2.2 i d)
  simpa [h.1,h.2.1] using b

theorem serial_size (A : CNF) (b : Nat) (e : b ≤ 2) :
    (words (A.chain b e)).length ≤ 11*A.m-1+b := by
  have h := words_bound (w:=1) (A.chain b e) (by intros; exact Nat.le_refl 1)
  have := A.nonempty
  simp only [CNF.chain,CNF.serial] at h ⊢; omega

theorem short_ranks (f : Spec) : Rank.K (format f) < 2^(2*f.prec+1) := by
  have h := f.large
  have u := Nat.lt_two_pow_self (n:=f.prec)
  have p : (format f).hi - (format f).lo = ((f.r+5+f.prec:Nat):Int) := by
    simp [format,peak]; omega
  have len : ((format f).hi-(format f).lo).toNat+2 ≤ 2^f.prec*2 := by
    rw [p,Int.toNat_natCast]; omega
  have z := Nat.mul_le_mul_left (2^f.prec) len
  rw [← Nat.mul_assoc,← Nat.pow_add] at z
  have b : Rank.B (format f) = 2^f.prec := by simp [Rank.B,format]
  rw [Rank.K,b,show 2*f.prec+1=f.prec+f.prec+1 by omega,Nat.pow_succ]
  have := Nat.pow_pos (n:=f.prec+f.prec) (by decide : (0:Nat) < 2)
  omega

end Wiring.Rows
