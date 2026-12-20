import Unified.PromiseQFormat

/-! Normalization preserves the ordinary semantics of every closed QBF.
No evaluation of the input truth is used by the translation. -/
open Wiring
namespace Unified
namespace Rails
namespace Endpoint
namespace Q
open Source

theorem stable (t : Tree) {n : Nat} (h : scopeOK n t = true)
    (a b : Assignment) (eq : ∀ j, j < n → a j = b j) : holds a t ↔ holds b t := by
  induction t generalizing a b n with
  | bit => rfl
  | ref j =>
    simp only [scopeOK,decide_eq_true_eq] at h
    rw [holds,holds,eq j h]
  | neg t ih => exact not_congr (ih h a b eq)
  | join c l r ih jh =>
    obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp h
    exact op_congr c (ih u a b eq) (jh v a b eq)
  | quant u t ih =>
    have f (p : Prop) : holds (push p a) t ↔ holds (push p b) t := by
      apply ih (n:=n+1) h
      rintro (_|j) l
      · rfl
      exact eq j (by omega)
    exact op_congr u (f _) (f _)

def onTop (t : Tree) : Pred := fun a => a (slots t)

theorem top_cnf (t : Tree) :
    cnf (normalized t).2 = fun a => cnf (aux t) a ∧ onTop t a := by
  change cnf (matrixRows t ++ matrixRows t) = _
  rw [cnf_append,matrixRows,cnf_append]
  funext a
  simp [cnf,sat,test,sign,onTop,unitRow]

theorem exposed (t : Tree) (h : scopeOK 0 t=true) :
    run 0 (order true t) (cnf (normalized t).2) = fun a => onTop t a ∧ valid t := by
  have live : Fixed 0 (order true t).length (onTop t) := by
    rw [arity]
    intro j _ l a b
    simp [onTop,assign,show slots t ≠ j by omega]
  have ok : run 0 (order true t) (cnf (aux t)) = Cond t true (slots t) (fun _ => slots t) :=
    sound t (by simp [Out]) (by simp [Out])
  funext a
  apply propext
  rw [top_cnf,fixed_run _ _ _ _ live,ok,Cond,evalAt,
    stable t h _ (fun _ => False) (by intros; omega)]
  simp [onTop,sign,valid]
  grind

theorem truth (t : Tree) (h : scopeOK 0 t = true) : Truth (compile t) ↔ valid t := by
  rw [compiled_eq]
  change run 0 (order true t ++ [false]) (cnf (normalized t).2) _ ↔ _
  rw [run_append,exposed t h,arity,Nat.zero_add,run,run]
  simp [bind,op,onTop,assign]

theorem normalizes (t : Tree) (h : scopeOK 0 t = true) :
    (compile t).n ≤ 2*size t+1 ∧ (compile t).m ≤ 4*size t+2 ∧
      (Truth (compile t) ↔ valid t) :=
  ⟨(linear t).1,(linear t).2,truth t h⟩

end Q


end Endpoint
end Rails
end Unified
