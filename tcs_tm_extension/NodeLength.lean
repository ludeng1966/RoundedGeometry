import NodeLayout

/-! The selected plan never supplies an unused share. The cost of
the abstract plan is exactly the number of nonliteral addresses in
the compiled table, counting each double as one gate. -/
namespace Wiring.Phase.Slices.Graph
open DAG
variable {α β : Type} {N k l a b j i : Nat}
variable {T U V : Table} {d : Node} {r : Root} {x y : β} {m : Algebra β}
variable {R : Type} [DecidableEq R] {rows : List R} {leaf : Nat → State R}
open Guards Input
variable {g : Input} {n d e p : Nat} {P Q : Plan α}

theorem powers_size (T : Table) (a : Nat) (c : Schedule) :
    (powers T a c).code.size=T.size+rounds c := by
  induction c with
  | zero => rfl
  | bit p b ih =>
    cases b <;> simp [powers,append,ih,rounds,Nat.add_assoc]

def Retained : Plan α → Prop
  | .empty | .seam _ => True
  | .join p q => Retained p ∧ Retained q
  | .share p c => Retained p ∧ factor c ≠ 0

theorem layout_size (h : Retained P) (T : Table) (j : Nat) :
    (layout T j P).root.code.size=T.size+P.cost := by
  induction P generalizing T j with
  | empty => rfl
  | seam => simp [layout,append,Plan.cost]
  | join p q l r =>
    rw [Retained] at h
    simp only [layout,append,Array.size_push,l h.1,r h.2,Plan.cost,Nat.add_assoc]
  | share p c ih =>
    rw [Retained] at h
    simp only [layout,ite_eq_right h.2,powers_size,ih h.1,Plan.cost,Nat.add_assoc]

theorem retain_direct (L : List α) : Retained (Plan.direct L) := by
  induction L <;> simp [Plan.direct,Retained, *]

theorem binary_factor (h : n<2^k) : factor (binary k n)=n := by
  have b := congrArg List.length (DAG.binary_ok h [()]).1
  exact by simpa [expansion,copy_size] using b

theorem retain_repeat {f : Nat → Nat → Plan g.Table} (b : n<2^k) (v : 0<p)
    (h : ∀ i j, j≤n → Retained (f i j)) :
    Retained (repeatPlan (g:=g) k p f a n) := by
  rw [repeatPlan]
  split
  · rename_i l
    have c := Nat.lt_of_le_of_lt (Nat.div_le_self n p) b
    have r : 2≤n/p := (Nat.le_div_iff_mul_le v).mpr l
    exact ⟨⟨h _ _ (by omega),by rw [binary_factor c];omega⟩,h _ _ (Nat.sub_le ..)⟩
  exact h _ _ (Nat.le_refl _)

theorem retain_assembly (g : Input) (f : Nat → Nat → Plan g.Table) (L : List Run)
    (h : ∀ r ∈ L, Retained (f r.start r.seams)) :
    Retained (g.assemble f L) := by
  induction L with
  | nil => trivial
  | cons r rs ih =>
    simp only [assemble,Retained]
    exact ⟨h _ (by simp),by split <;> trivial,ih (fun u m => h u (by simp [m]))⟩

theorem parts_le {f : Nat → Nat} (rise : ∀ i j,i≤j → f i≤f j) (k a n : Nat)
    (r : Run) (m : r ∈ partitionBy f k a n) : r.seams ≤ n := by
  induction k generalizing a n with
  | zero => simp [partitionBy] at m
  | succ k ih =>
    rw [partitionBy] at m
    dsimp only at m
    split at m
    · rcases List.mem_cons.mp m with h|t
      · rw [h];exact (seek_ok f rise a n).1
      exact Nat.le_trans (ih _ _ t) (by omega)
    rw [List.mem_singleton.mp m]
    exact Nat.le_refl _

theorem retain_recurse (g : Input) (e a : Nat) (S : List Nat)
    (b : n<2^k) (d : Nat) : Retained (g.recurse k e d S a n) := by
  induction d generalizing a n S with
  | zero =>
    rw [recurse]
    exact retain_repeat b (by decide) (fun _ _ _ => retain_direct _)
  | succ d ih =>
    rw [recurse]
    apply retain_repeat b (period_pos _ _)
    intro u m l
    split
    · exact retain_direct _
    apply retain_assembly
    intro r hr
    have t := parts_le (f:=g.lattice u (coarsest e S-1)) (g.lattice_rise _ _) 35 u m r hr
    exact ih _ _ (by omega)

theorem retain_build (g : Input) (n : Nat) : Retained (g.build n) := by
  simp only [Input.build]
  split
  · exact retain_direct _
  apply retain_assembly
  intro r m
  have b := parts_le (f:=g.score) (fun _ _ l => (g.order l).1) (g.runBound n) 0 n r m
  exact retain_recurse g _ _ _ (Nat.lt_of_le_of_lt b (Nat.lt_log2_self (n:=n))) _

end Wiring.Phase.Slices.Graph
