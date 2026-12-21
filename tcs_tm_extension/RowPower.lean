import RowRecord

/-! Binary doubling via a bounded loop. Only the first occurrence of
a periodic subproblem is evaluated by the caller. -/
namespace Uniform
open Counting
variable {X Y Z : Type} {μ : X → Nat} {f g h : X → Nat} {m n k i j : Nat}
variable {E : Env X} {G : Env Y} {F : Env Z} {r : Y → X}
variable {u v w : X → Word} {x : X} {s : Bank}
variable {a b : X → Bool}
open Wiring.Phase.Slices
namespace Border
variable {s₁ s₂ : Fin 3} {l t : (x : X) → Port (Fin (f x))}
variable {p q : (x : X) → State (Fin (f x))}
variable {P : (x : X) → List (Hub (Fin (f x)) × Hub (Fin (f x)))} 
open Wiring.Phase.DAG
variable {u₁ u₂ : Incoming f}
variable {w₁ : X → Nat}

def schedule (k n j : Nat) := Wiring.Phase.DAG.binary j (n/2^(k-j))

theorem schedule_next (n : Nat) (a : j<k) :
    schedule k n (j+1)=.bit (schedule k n j) (decide (n/2^(k-j-1)%2=1)) := by
  rw [schedule,Wiring.Phase.DAG.binary,Nat.div_div_eq_div_mul,← Nat.pow_succ,
    show (k-(j+1)).succ=k-j by omega,Nat.sub_add_eq]
  rfl

theorem Saved.repeat (a : Saved E g u₁) (b : ∀ x, Short (u₁ x)) (n : Num E f)
    (k : Num E g) (l : Num E h) (m : Binary E w₁) :
    Saved E g (fun x => power none (u₁ x) (chain (rows (f x))) (Wiring.Phase.DAG.binary (h x) (w₁ x))) := by
  let S := fun x j => power none (u₁ x) (chain (rows (f x))) (schedule (h x) (w₁ x) j)
  apply Calc.eq (u:=fun x => record (g x) (S x (h x))) _ (by simp [S,schedule])
  apply Calc.iterate (state:=fun x j => record (g x) (S x j)) l (Saved.empty k f).data
    (cellsSmall n.size k.size) (fun x _ _ => cellWidth (short_power (b x) _) _)
  intro Y G r j e u t z
  have p : Saved (f:=fun y => f (r y)) G (fun y => g (r y))
      (fun y => S (r y) (j y)) := z
  have q := p.join p (n.lift e) (k.lift e)
  have bit := (((m.lift e).div t.twoPow).mod (.const 2)).same (.const 1)
  apply (Saved.choose bit ((a.lift e).join q (n.lift e) (k.lift e)) q).data.eq
  intro y
  dsimp only [S]
  rw [schedule_next _ (u y),power]

def output (o : Nat × Bool) := true::o.2::Uniform.binary o.1

def readResult {n : Nat} (u : Option (State (Fin n))) :=
  (finalCount (rows n) (contents u),finalReach (contents u))

theorem Saved.result (a : Saved E g u₁) (h : Num E f) (k : Num E g)
    (b : ∀ x, (readResult (u₁ x)).1 < 2^g x) :
    Calc E (fun x => output (readResult (u₁ x))) := by
  obtain ⟨z,f⟩ := (a.read k).2.final h k
  exact (f.cons ((z.eq (fun x => Nat.mod_eq_of_lt (b x))).write)).push true

end Border
end Uniform
