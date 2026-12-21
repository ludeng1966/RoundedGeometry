import TapeLoopStep

/-! A polynomial number of iterations of a uniform transition.
The size condition is on reachable words only. The body can read
the input, the old word, and the remaining iteration count. -/
namespace Uniform
open Counting
variable {X Y Z : Type} {μ : X → Nat} {f g h : X → Nat} {m n k i j : Nat}
variable {E : Env X} {G : Env Y} {F : Env Z} {r : Y → X}
variable {u v w : X → Word} {x : X} {s : Bank}
variable {a b : X → Bool}
variable {state : X → Nat → Word} {cap : X → Nat}

theorem Calc.iterate (count : Num E f) (start : Calc E (fun x => state x 0))
    (sz : Small E.size cap) (bd : ∀ x j, j ≤ f x → (state x j).length ≤ cap x)
    (body : ∀ {Y : Type} {G : Env Y} {r : Y → X} {j : Y → Nat},
      Ext E G r → (∀ y, j y < f (r y)) → Num G (fun y => f (r y)-j y-1) →
      Calc G (fun y => state (r y) (j y)) → Calc G (fun y => state (r y) (j y+1))) :
    Calc E (fun x => state x (f x)) := by
  intro k l
  have lift := inLoop l f state
  have rem : Num (loopEnv E k f state) (fun a => f a.arg-a.j-1) := by
    apply Calc.input (i:=k+1) (by simp [loopEnv])
    · simp only [unary_len]
      exact (count.size.pull lift.size).le (by intro y;omega)
    intro x; simp [loopEnv,record]
  have cur : Calc (loopEnv E k f state) (fun a => state a.arg a.j) := by
    apply Calc.input (i:=k) (by simp [loopEnv])
    · exact (sz.pull lift.size).le (fun y => bd _ _ (Nat.le_of_lt y.bound))
    intro x; simp [loopEnv,record]
  obtain ⟨c,p,cp,exec⟩ := body lift Frame.bound rem cur (k+2) (Nat.le_refl _)
  obtain ⟨u,q,cq,e⟩ := start k l
  obtain ⟨v,g,cg,r⟩ := count (k+1) (by omega)
  obtain ⟨z,cz,d⟩ := sz
  have fee : Poly (fun n => tickPrice (p n) (z n)) :=
    .add (.add (.const 1) (cp.add (((cz.mul (.const 2)).add (.const 1)).add
      ((cz.mul (.const 8)).add (.const 2))))) (.const 1)
  refine ⟨u ;; v ;; .loop (more (k+1)) (cycleBody k c),_,
    cq.add (cg.add ((cg.mul fee).add (.const 1))),fun x s h => ?_⟩
  have a := r x _ (h.write l (state x 0))
  have b := a.length (k+1)
  simp only [at_set,unary_len,off_set s _ (show k+1 ≠ k by omega),
    h.blank (k+1) (by omega),List.length_nil,Nat.zero_add] at b
  have t := iteration (state:=state) (p:=p) (f:=f) h l exec
    (fun j hj => Nat.le_trans (bd x j hj) (d x)) (Nat.zero_add (f x))
  exact (e x s h).seq (a.seq (t.moreTime (Nat.add_le_add_right (Nat.mul_le_mul_right _ b) _)))

theorem Num.succ (n : Num E f) : Num E (fun x => f x+1) :=
  (Calc.push n true).eq (by intro x; exact (unary_succ _).symm)

theorem Num.zeroTest (n : Num E f) : Bit E (fun x => decide (f x = 0)) :=
  (Calc.empty n).eq (by intro x; cases f x <;> simp [unary_succ])

theorem Num.pred (n : Num E f) : Num E (fun x => f x-1) :=
  (Calc.tail n).eq (by intro x; dsimp only; cases f x <;> simp [unary_succ])

theorem Calc.drop (a : Calc E u) (b : Num E f) : Calc E (fun x => (u x).drop (f x)) := by
  apply Calc.iterate (state:=fun x j => (u x).drop j) b
    (a.eq (by simp)) a.size (by intro x j _; simp)
  intro Y G r j _ _ _ p
  exact p.tail.eq (by intro x; rw [List.tail_drop])

theorem Num.sub (a : Num E f) (b : Num E g) : Num E (fun x => f x-g x) :=
  (Calc.drop a b).eq (by intro x; simp [unary])

end Uniform
