import Unified.PromiseQJoin

/-! Local correctness of the activation translation, with no conditions
on the free context other than freshness of the allocated block. -/
open Wiring
namespace Unified
namespace Rails
namespace Endpoint
namespace Q
open Source

theorem binding (i p : Nat) (t : Tree) (s u : Bool) (e : Env) (a : Assignment)
    (gp : p ≠ i) (g : ∀ j, e j ≠ i) :
    bind i (phase s u) (Cond t s p (push i e)) a ↔ Cond (.quant u t) s p e a := by
  have env (b : Bool) : readEnv (push i e) (assign a i b) = push (b=true) (readEnv e a) := by
    funext j
    cases j <;> simp [push,readEnv,assign,g]
  simp only [bind,Cond,evalAt,env,holds,Bool.false_eq_true]
  rw [← sign_op]
  have ap (b : Bool) : assign a i b p = a p := by simp [assign,gp]
  simp only [ap]
  cases phase s u <;> simp only [op] <;> grind

theorem sound (t : Tree) {i p : Nat} {e : Env} {s : Bool}
    (gp : Out i (slots t) p) (ge : ∀ j, Out i (slots t) (e j)) :
    run i (order s t) (cnf (rows i p e s t)) = Cond t s p e := by
  induction t generalizing i p e s with
  | bit b =>
    funext a
    cases s <;> cases b <;> simp [run,order,rows,cnf,sat,test,sign,Cond,evalAt,holds,unitRow]
  | ref j =>
    funext a
    simp [run,order,rows,cnf,sat,test,sign,Cond,evalAt,holds,readEnv,impliesRow]
    grind
  | neg t ih =>
    rw [order,rows,ih gp ge]
    funext a
    simp only [Cond,evalAt,holds,sign_neg]
  | quant u t ih =>
    simp only [slots,Out] at gp ge
    have names : ∀ j, Out i (slots t) (push (i+slots t) e j) := by
      rintro (_|j)
      · simp [push,Out]
      simp only [push,Out]; have := ge j; omega
    rw [order,rows,run_append,arity,ih (by unfold Out; omega) names,run,run]
    funext a
    exact propext (binding _ _ _ _ _ _ _ (by omega) (fun j => by have := ge j; omega))
  | join c l r ih jh =>
    simp only [slots,Out] at gp ge
    let x := i+slots l+slots r
    have L : ∀ j, Out i (slots l) (e j) := by
      intro j; have := ge j; unfold Out; omega
    have R : ∀ j, Out (i+slots l) (slots r) (e j) := by
      intro j; have := ge j; unfold Out; omega
    have T : ∀ j, Out x 2 (e j) := by
      intro j; have := ge j; unfold Out x; omega
    have left := ih (s:=s) (p:=x) (by unfold Out x; omega) L
    have right := jh (s:=s) (p:=x+1) (by unfold Out x; omega) R
    have rf : Fixed i (order s l).length (cnf (rows (i+slots l) (x+1) e s r)) := by
      rw [arity]
      exact cnf_fixed (names _ (by intros; unfold Out; omega) (by unfold Out x; omega) L)
    have hf : Fixed (i+(order s l).length) (order s r).length (Cond l s x e) := by
      rw [arity,arity]
      exact cond_fixed R (by unfold Out x; omega) _ _
    have g1 : Fixed i (order s l).length (cnf (gate (phase s c) p x (x+1))) := by
      rw [arity]
      apply gate_fixed <;> unfold Out <;> omega
    have g2 : Fixed (i+(order s l).length) (order s r).length
        (cnf (gate (phase s c) p x (x+1))) := by
      rw [arity,arity]
      apply gate_fixed <;> unfold Out <;> omega
    rw [order,rows,run_append,cnf_append,cnf_append,
      distribute _ _ _ _ _ _ _ left rf hf g1 g2,List.length_append,arity,arity,right,← Nat.add_assoc]
    funext a
    apply propext
    refine (activate x p (phase s c) (evalAt l s e) (evalAt r s e) a
      (by unfold Out x; omega) (preserve T _ _) (preserve T _ _)).trans ?_
    simp only [Cond,evalAt,holds,sign_op]

end Q


end Endpoint
end Rails
end Unified
