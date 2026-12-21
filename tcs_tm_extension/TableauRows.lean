import TableauShape

/-! A push increases stack depth by at most one. The cells of the
previous row are strictly earlier in the gate order, including at
the isolated final output cell. -/
namespace Uniform
open Counting
variable {X Y Z : Type} {μ : X → Nat} {f g h : X → Nat} {m n k i j : Nat}
variable {E : Env X} {G : Env Y} {F : Env Z} {r : Y → X}
variable {u v w : X → Word} {x : X} {s : Bank}
variable {a b : X → Bool}
open Wiring.Rows
variable {A B : Type} {enc : A → Word} {src : B → Word} {r₁ r₂ : A → Nat}
namespace Tableau
open Layout
namespace Ver
variable {M : Ver} {z : X → Site M.sheet}

theorem moved (a : Move) (s : Bank) (i : Nat) : (a.act s i).length ≤ (s i).length+1 :=
  (Runs.one a s).length i

theorem one_step (p : Machine) (c : Conf) (i : Nat) :
    ((step p c).2 i).length ≤ (c.2 i).length+1 := by
  unfold step
  cases p[c.1]? with
  | none => exact Nat.le_succ _
  | some a =>
    cases a with
    | move a _ => exact moved a c.2 i
    | test => exact Nat.le_succ _

theorem at_size (x : Word) (v : Bits) (n i : Nat) :
    ((M.atRow x v n).2 i).length ≤ x.length+M.guess x.length+n := by
  induction n with
  | zero => simp [atRow,steps,init,inputs];split <;> try split
            all_goals simp
  | succ n ih => exact Nat.le_trans (one_step _ _ _) (Nat.succ_le_succ ih)

abbrev Pt (M : Ver) := Site M.sheet
def timeIdx (M : Ver) (p : Pt M) := M.timeAt p.word p.pos
def colIdx (M : Ver) (p : Pt M) := M.col p.word p.pos

def previous (M : Ver) (p : Pt M) (v : Bits) : Conf :=
  if M.timeIdx p=0 then (M.code.length,fun _ => [])
  else M.atRow p.word v (M.timeIdx p-1)

theorem time_max (p : Pt M) : M.timeIdx p≤M.time p.word.length+1 := by
  have u := M.width_pos p.word
  have l : p.pos<(M.time p.word.length+1)*M.width p.word+1 := p.bound
  unfold timeIdx timeAt
  apply Nat.le_of_lt_succ
  rw [Nat.div_lt_iff_lt_mul u,Nat.succ_mul]
  omega

theorem col_ok (p : Pt M) : M.colIdx p < M.width p.word :=
  Nat.mod_lt _ (M.width_pos _)

theorem prev_size (p : Pt M) (v : Bits) (i : Nat) :
    ((M.previous p v).2 i).length < M.height p.word := by
  unfold previous;split
  · exact M.height_pos _
  have := time_max p
  exact Nat.lt_of_le_of_lt (at_size p.word v (M.timeIdx p-1) i) (by unfold height;omega)

def prevIndex (M : Ver) (p : Pt M) (i : Nat) := (M.timeIdx p-1)*M.width p.word+i

theorem index_ok (p : Pt M) (h : M.timeIdx p≠0) (b : i<M.width p.word) :
    M.prevIndex p i<p.pos ∧ M.timeAt p.word (M.prevIndex p i)=M.timeIdx p-1 ∧
    M.col p.word (M.prevIndex p i)=i := by
  have u := M.width_pos p.word
  have z := index_div u b (M.timeIdx p-1)
  refine ⟨?_,z⟩
  have q : M.timeIdx p*M.width p.word ≤ p.pos := Nat.div_mul_le_self .. 
  rw [show M.timeIdx p = M.timeIdx p-1+1 by omega,Nat.succ_mul] at q
  unfold prevIndex;omega

theorem prev_entry (p : Pt M) (v : Bits) (h : M.timeIdx p≠0) (b : i<M.width p.word) :
    M.entry p.word (M.prevIndex p i) v = M.row p.word (M.previous p v) i := by
  obtain ⟨l,a,c⟩ := index_ok p h b
  have u : p.pos<M.cells p.word := p.bound
  rw [entry,ite_eq_right (by omega),previous,ite_eq_right h,a,c]

theorem prev_zero (p : Pt M) (v : Bits) (h : M.timeIdx p=0) (i : Nat) :
    M.row p.word (M.previous p v) i = false := by
  rw [previous,ite_eq_left h,row]
  split
  · simp;omega
  simp [see,symbol]

theorem step_eq (p : Pt M) (v : Bits) (h : M.timeIdx p ≠ 0) :
    M.atRow p.word v (M.timeIdx p) = step M.code (M.previous p v) := by
  rw [previous,ite_eq_right h]
  have e (j : Nat) (l : j ≠ 0) :
      M.atRow p.word v j=step M.code (M.atRow p.word v (j-1)) := by
    cases j with
    | zero => contradiction
    | succ => rfl
  exact e _ h

theorem last_row (p : Pt M) (v : Bits) (h : p.pos+1=M.cells p.word) :
    M.previous p v=M.atRow p.word v (M.time p.word.length) := by
  have e : p.pos=(M.time p.word.length+1)*M.width p.word := Nat.succ.inj h
  have z : M.timeIdx p=M.time p.word.length+1 := by
    rw [timeIdx,timeAt,e,Nat.mul_div_cancel _ (M.width_pos _)]
  simp [previous,z]

end Ver
end Tableau
end Uniform
