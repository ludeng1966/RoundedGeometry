import ReturnTime

/-! Reserve one stack outside the finite footprint of an existing
program. Its contents and size cannot affect the cost of the program. -/
namespace Uniform
open Counting
variable {X Y Z : Type} {μ : X → Nat} {f g h : X → Nat} {m n k i j : Nat}
variable {E : Env X} {G : Env Y} {F : Env Z} {r : Y → X}
variable {u v w : X → Word} {x : X} {s : Bank}
variable {a b : X → Bool}

def Move.bound : Move → Nat
  | .skip => 0
  | .push i _ | .pop i => i+1

def Code.bound : Code → Nat
  | .doOne a => a.bound
  | .seq p q => max p.bound q.bound
  | .cond t p q => max (t.i+1) (max p.bound q.bound)
  | .loop t p => max (t.i+1) p.bound

theorem Move.keep {z : Move} (b : z.bound ≤ k) (s : Bank) (v : Word) :
    z.act (set s k v) = set (z.act s) k v := by
  cases z with
  | skip => rfl
  | pop i =>
    have n : i ≠ k := by change i+1≤k at b;omega
    simp only [act,off_set _ _ n,disjoint _ _ _ (Ne.symm n)]
  | push i r =>
    have n : i ≠ k := by change i+1≤k at b;omega
    simp only [act,off_set _ _ n,disjoint _ _ _ (Ne.symm n)]

theorem Test.keep {t : Test} (b : t.i+1≤k) (s : Bank) (v : Word) :
    t.on (set s k v)=t.on s := by
  rw [on, off_set _ _ (show t.i≠k by omega)]; rfl

theorem Runs.frame {p : Code} {u : Bank} (h : Runs p s u n) (l : p.bound≤k) (r : Word) :
    Runs p (set s k r) (set u k r) n := by
  induction h with
  | one a s =>
    rw [← Move.keep (show a.bound ≤ k from l)]
    exact .one ..
  | seq _ _ ih jh =>
    rw [Code.bound,Nat.max_le] at l
    exact (ih l.1).seq (jh l.2)
  | @choose t p q s u n _ ih =>
    rw [Code.bound,Nat.max_le,Nat.max_le] at l
    apply Runs.choose
    rw [Test.keep l.1]
    apply ih;split
    · exact l.2.1
    exact l.2.2
  | exit a =>
    rw [Code.bound,Nat.max_le] at l
    exact .exit ((Test.keep l.1 _ r).trans a)
  | again a _ _ ih jh =>
    have l' := l
    rw [Code.bound,Nat.max_le] at l
    exact .again ((Test.keep l.1 _ r).trans a) (ih l.2) (jh l')
  | moreTime _ e ih => exact (ih l).moreTime e

end Uniform
