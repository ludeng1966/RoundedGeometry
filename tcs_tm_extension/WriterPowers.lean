import WriterBits

/-! Emit the doubling subgraph in a number of iterations given by
the length of the powering schedule. No repeated child is expanded. -/
namespace Uniform
open Counting
variable {X Y Z : Type} {μ : X → Nat} {f g h : X → Nat} {m n k i j : Nat}
variable {E : Env X} {G : Env Y} {F : Env Z} {r : Y → X}
variable {u v w : X → Word} {x : X} {s : Bank}
variable {a b : X → Bool}
open Wiring.Phase Wiring.Phase.Slices Wiring.Phase.DAG
namespace Writer
variable {K I J L M N A D : X → Nat} {T U : Graph.Table} {addr : Nat} {c : Schedule}

def batch (k i a : Nat) (c : Schedule) :=
  header (rounds c) ++ pushes k i a c

theorem tip_fast (i : Binary E I) (n : Binary E N) :
    Binary E (fun x => tip (I x) (N x)) :=
  ((n.same (.const 0)).bin (.const 0) (i.add n)).eq (by simp [tip])

theorem batch_bit {t : X → Schedule} (k : Num E K) (i : Binary E I) (a : Binary E A)
    (b₀ : Bit E b) (q : Calc E (fun x => batch (K x) (I x) (A x) (t x))) :
    Calc E (fun x => batch (K x) (I x) (A x) (.bit (t x) (b x))) := by
  obtain ⟨n,v⟩ := read_header (f:=fun x => rounds (t x))
    (u:=fun x => pushes (K x) (I x) (A x) (t x)) q
  have p := tip_fast i n.binary
  have d := join k p p
  have u := join k a ((i.add n.binary).add (.const 1))
  apply (b₀.ite (n.succ.succ.header.append ((v.append d).append u))
    (n.succ.header.append (v.append d))).eq
  intro x
  cases b x <;> simp [batch,pushes,rounds]

theorem batch_fast (k : Num E K) (i : Binary E I) (a : Binary E A)
    (l : Num E L) (m : Binary E M) :
    Calc E (fun x => batch (K x) (I x) (A x) (DAG.binary (L x) (M x))) := by
  let S := fun x j => batch (K x) (I x) (A x) (Border.schedule (L x) (M x) j)
  have r := (Small.const 2).mul l.size
  have z := (r.add (.const 1)).add (r.mul (((Small.const 2).mul k.size).add (.const 1)))
  apply Calc.eq (u:=fun x => S x (L x)) _ (by simp [S,Border.schedule])
  apply Calc.iterate (state:=S) l (Calc.const [false]) z
  · intro x j b
    have h := count_le j (M x / 2^(L x-j))
    have e : rounds (Border.schedule (L x) (M x) j) ≤ 2*L x := by
      unfold Border.schedule;omega
    dsimp only [S,batch]
    rw [List.length_append,header_length,pushes_size]
    exact Nat.add_le_add (Nat.add_le_add_right e _) (Nat.mul_le_mul_right _ e)
  intro Y G r j e v u old
  have bit := (((m.lift e).div u.twoPow).mod (.const 2)).same (.const 1)
  apply (batch_bit (t:=fun y => Border.schedule (L (r y)) (M (r y)) (j y))
    (k.lift e) (i.lift e) (a.lift e) bit old).eq
  intro y
  dsimp only [S]
  rw [Border.schedule_next _ (v y)]

theorem schedule_fast (k : Num E K) (i : Binary E I) (a : Binary E A)
    (l : Num E L) (m : Binary E M) :
    Num E (fun x => rounds (DAG.binary (L x) (M x))) ∧
    Calc E (fun x => pushes (K x) (I x) (A x) (DAG.binary (L x) (M x))) :=
  read_header (batch_fast k i a l m)

end Writer
end Uniform
