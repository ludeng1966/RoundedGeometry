import Unified.PromiseQGenerate

/-! Independent children have disjoint blocks of bound variables. The
truth of an unselected child is never required. Choices for the two
activation bits precede both child blocks, including their universals. -/
open Wiring
namespace Unified
namespace Rails
namespace Endpoint
namespace Q
open Source

theorem distribute (i : Nat) (l r : List Bool) (L R G H : Pred)
    (left : run i l L = H)
    (rf : Fixed i l.length R) (hf : Fixed (i+l.length) r.length H)
    (g1 : Fixed i l.length G) (g2 : Fixed (i+l.length) r.length G) :
    run i (l++r) (fun a => (L a ∧ R a) ∧ G a) =
      fun a => (H a ∧ run (i+l.length) r R a) ∧ G a := by
  rw [run_append]
  have inner : run i l (fun a => (L a ∧ R a) ∧ G a) = fun a => (H a ∧ R a) ∧ G a := by
    funext a
    apply propext
    rw [fixed_run _ _ _ _ g1,fixed_run _ _ _ _ rf,left]
  rw [inner]
  funext a
  apply propext
  rw [fixed_run _ _ _ _ g2,fixed_before _ _ _ _ hf]

theorem table2 (u : Bool) (a l r : Prop) :
    let f := fun x y : Prop => ((x → l) ∧ (y → r)) ∧ (a → op u x y)
    ((f True True ∨ f False True) ∨ (f True False ∨ f False False)) ↔
      (a → op u l r) := by
  cases u <;> simp [op] <;> grind

theorem activate (x p : Nat) (u : Bool) (L R : Pred) (a : Assignment)
    (g : Out x 2 p) (lf : Fixed x 2 L) (rf : Fixed x 2 R) :
    run x [false,false]
      (fun v => ((v x → L v) ∧ (v (x+1) → R v)) ∧ cnf (gate u p x (x+1)) v) a ↔
      (a p → op u (L a) (R a)) := by
  have l : ∀ b c, L (assign (assign a (x+1) c) x b) ↔ L a :=
    fun _ _ => (lf x (by omega) (by omega) _ _).trans (lf (x+1) (by omega) (by omega) _ _)
  have r : ∀ b c, R (assign (assign a (x+1) c) x b) ↔ R a :=
    fun _ _ => (rf x (by omega) (by omega) _ _).trans (rf (x+1) (by omega) (by omega) _ _)
  have pp : ∀ b c, assign (assign a (x+1) c) x b p ↔ a p := by
    intro b c
    unfold Out at g
    simp [assign,show p ≠ x by omega,show p ≠ x+1 by omega]
  simp only [run,bind,gate_sat,l,r,pp]
  have sx : ∀ b c, assign (assign a (x+1) c) x b x ↔ b=true := by simp [assign]
  have sy : ∀ b c, assign (assign a (x+1) c) x b (x+1) ↔ c=true := by simp [assign]
  simp only [sx,sy,Bool.false_eq_true]
  exact table2 u (a p) (L a) (R a)

def readEnv (e : Env) (a : Assignment) : Assignment := fun i => a (e i)
def evalAt (t : Tree) (s : Bool) (e : Env) (a : Assignment) :=
  sign s (holds (readEnv e a) t)
def Cond (t : Tree) (s : Bool) (p : Nat) (e : Env) (a : Assignment) :=
  a p → evalAt t s e a

theorem preserve {e : Env} {i n : Nat} (h : ∀ j, Out i n (e j)) (s : Bool) (t : Tree) :
    Fixed i n (evalAt t s e) := by
  intro j l r a b
  have eq : readEnv e (assign a j b) = readEnv e a := by
    funext k
    have m := h k
    unfold Out at m
    simp [readEnv,assign,show e k ≠ j by omega]
  rw [evalAt,evalAt,eq]

theorem cond_fixed {e : Env} {i n p : Nat} (h : ∀ j, Out i n (e j))
    (k : Out i n p) (s : Bool) (t : Tree) : Fixed i n (Cond t s p e) := by
  intro j l r a b
  unfold Out at k
  rw [Cond,Cond,preserve h s t j l r]
  simp [assign,show p ≠ j by omega]

theorem gate_fixed {i n p x y : Nat} (a : Out i n p) (b : Out i n x) (c : Out i n y)
    (u : Bool) : Fixed i n (cnf (gate u p x y)) := by
  intro j l r v d
  unfold Out at *
  rw [gate_sat,gate_sat]
  simp [assign,show p ≠ j by omega,show x ≠ j by omega,show y ≠ j by omega]

end Q


end Endpoint
end Rails
end Unified
