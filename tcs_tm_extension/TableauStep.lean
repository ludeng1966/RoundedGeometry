import TableauStart

/-! Local equations for every instruction in the finite control. -/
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

theorem table_peek (i : Nat) (h : i<tapes M.code) (b : Bool) :
    Built (S:=M.sheet) (fun x v => see (M.previous x v).2 i 0 b) :=
  inspect (M:=M) (a:=fun _ => i) (j:=fun _ => 0) (b:=fun _ => b)
    (fun _ => .const _) (fun _ => .const _) (fun _ => .const _) (fun _ => h)

theorem result_test (t : Test) (h : t.i<tapes M.code) :
    Built (S:=M.sheet) (fun x v => t.on (M.previous x v).2) := by
  have a := table_peek t.i h false
  have b := table_peek t.i h true
  apply (a.ite (b.unary (fun d => t.see (some d))) (.const (t.see none))).eq
  intro x v
  simp only [Test.on,see,symbol]
  cases ((M.previous x v).2 t.i) <;> rfl

theorem stored (M : Ver) : Built (S:=M.sheet) (fun x v => M.content x (M.previous x v).2) :=
  inspect (M:=M) (a:=M.addr) (j:=M.pos) (b:=M.dataBit)
    (fun q => (coordinates q).1) (fun q => (coordinates q).2.1) (fun q => (coordinates q).2.2)
    (fun x => M.stack_bound (col_ok x))

theorem act_bits (M : Ver) (a : Move) :
    Built (S:=M.sheet) (fun x v => M.content x (a.act (M.previous x v).2)) := by
  cases a with
  | skip => exact M.stored
  | pop i =>
    have u := inspect (M:=M) (a:=M.addr) (j:=fun x => M.pos x+1) (b:=M.dataBit)
      (fun q => (coordinates q).1) (fun q => (coordinates q).2.1.succ)
      (fun q => (coordinates q).2.2) (fun x => M.stack_bound (col_ok x))
    apply ((M.onStack i).ite u M.stored).eq
    intro x v
    by_cases e : M.addr x=i <;> simp [content,see,Move.act,e]
  | push i b =>
    have u := inspect (M:=M) (a:=M.addr) (j:=fun x => M.pos x-1) (b:=M.dataBit)
      (fun q => (coordinates q).1) (fun q => (coordinates q).2.1.pred)
      (fun q => (coordinates q).2.2) (fun x => M.stack_bound (col_ok x))
    have d := M.flagData.ite (.const b) (.const true)
    apply ((M.onStack i).ite (M.zeroAt.ite d u) M.stored).eq
    intro x v
    by_cases e : M.addr x=i
    · cases l : M.pos x <;> simp [content,see,Move.act,e,l,symbol]
    simp [content,see,Move.act,e]

theorem set_pc (k : Nat) : Built (S:=M.sheet) (fun x _ => decide (k=M.colIdx x)) :=
  .flag (fun q => (Num.const k).same (coord q).2)

theorem one_inst {a : Inst} (h : a ∈ M.code) :
    Built (S:=M.sheet) (fun x v => M.row x.word (a.next (M.previous x v).2) (M.colIdx x)) := by
  cases a with
  | move op k =>
    apply (M.inControl.ite (set_pc k) (M.act_bits op)).eq
    intro x v
    by_cases l : M.colIdx x<M.code.length <;> simp [l,row] <;> rfl
  | test t k l =>
    have c := (result_test t (tape_bound h)).ite (set_pc k) (set_pc l)
    apply (M.inControl.ite c M.stored).eq
    intro x v
    by_cases a : M.colIdx x<M.code.length
    · simp [a,row]
      cases p : t.on (M.previous x v).2 <;> simp [Inst.next,p]
    simp [a,row];rfl

theorem partial_step (M : Ver) (k : Nat) (h : k ≤ M.code.length) :
    Built (S:=M.sheet) (fun x v =>
      let c := M.previous x v
      M.row x.word (if c.1<k then step M.code c else c) (M.colIdx x)) := by
  induction k with
  | zero =>
    simpa using watch (M:=M) (i:=M.colIdx) (fun q => (coord q).2) col_ok
  | succ k ih =>
    have l : k<M.code.length := h
    apply ((active k l).ite (one_inst (M:=M) (List.getElem_mem l)) (ih (by omega))).eq
    intro x v
    dsimp only
    by_cases e : (M.previous x v).1=k
    · simp [e,step,List.getElem?_eq_getElem l]
    have t : (M.previous x v).1 < k+1 ↔ (M.previous x v).1<k := by omega
    simp [e,t]

theorem step_cells (M : Ver) :
    Built (S:=M.sheet) (fun x v => M.row x.word (step M.code (M.previous x v)) (M.colIdx x)) := by
  apply (M.partial_step _ (Nat.le_refl _)).eq
  intro x v
  dsimp only; split
  · rfl
  rename_i g; rw [step,List.getElem?_eq_none (Nat.le_of_not_lt g)]

end Ver
end Tableau
end Uniform
