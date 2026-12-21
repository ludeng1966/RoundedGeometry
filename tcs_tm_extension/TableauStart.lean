import TableauAccess

/-! First row. The input word is hardwired by the polynomial-time
writer. The second stack reads the witness wires, excluding the
last auxiliary wire, even if the verifier asks past the witness. -/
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

def addr (M : Ver) (x : M.Pt) := M.stack x.word (M.colIdx x)
def pos (M : Ver) (x : M.Pt) := M.index x.word (M.colIdx x)
def dataBit (M : Ver) (x : M.Pt) := M.data x.word (M.colIdx x)
def content (M : Ver) (x : M.Pt) (s : Bank) := see s (M.addr x) (M.pos x) (M.dataBit x)

theorem inControl (M : Ver) :
    Built (S:=M.sheet) (fun x _ => decide (M.colIdx x<M.code.length)) :=
  .flag (fun a => (coord a).2.lt (.const _))

theorem onStack (M : Ver) (i : Nat) :
    Built (S:=M.sheet) (fun x _ => decide (M.addr x=i)) :=
  .flag (fun a => (coordinates a).1.same (.const _))

theorem flagData (M : Ver) : Built (S:=M.sheet) (fun x _ => M.dataBit x) :=
  .flag (fun a => (coordinates a).2.2)

theorem zeroAt (M : Ver) : Built (S:=M.sheet) (fun x _ => decide (M.pos x=0)) :=
  .flag (fun a => (coordinates a).2.1.zeroTest)

theorem symbol_none (b : Bool) : symbol none b=false := by cases b <;> rfl

theorem input_sym (M : Ver) :
    Built (S:=M.sheet) (fun x _ => symbol x.word[M.pos x]? (M.dataBit x)) := by
  apply Built.flag
  intro X E z h
  obtain ⟨_,j,d⟩ := coordinates h
  apply (d.select (h.word.get j false) (j.lt h.word.length)).eq
  intro x; by_cases l : M.index (z x).word (M.colIdx (z x))<(z x).word.length <;>
    simp [symbol,pos,dataBit,l]

theorem witness_sym (M : Ver) :
    Built (S:=M.sheet) (fun x v =>
      symbol (pack (M.guess x.word.length) v)[M.pos x]? (M.dataBit x)) := by
  let i := fun x => min (M.pos x) (M.guess x.word.length)
  have p : Name i := fun a =>
    (coordinates a).2.1.min (a.word.length.poly M.gv)
  have a : Built (S:=M.sheet) (fun x _ => decide (M.pos x<M.guess x.word.length)) :=
    .flag (fun h => (coordinates h).2.1.lt (h.word.length.poly M.gv))
  have v := primary (M:=M) (i:=i) @p (by intro x;unfold i vars;omega)
  apply (a.ite (M.flagData.ite v (.const true)) (.const false)).eq
  intro x ξ
  by_cases e : M.pos x<M.guess x.word.length
  · rw [pack_entry e]
    simp [symbol,e,i,Nat.min_eq_left (Nat.le_of_lt e)]
  simp [e,symbol_none]

theorem initial_cells (M : Ver) :
    Built (S:=M.sheet) (fun x v => M.row x.word (M.init x.word v) (M.colIdx x)) := by
  have c : Built (S:=M.sheet) (fun x _ => decide (0=M.colIdx x)) :=
    .flag (fun q => (Num.const 0).same (coord q).2)
  apply (M.inControl.ite c ((M.onStack 0).ite M.input_sym
    ((M.onStack 1).ite M.witness_sym (.const false)))).eq
  intro x ξ
  by_cases h : M.colIdx x<M.code.length
  · simp [row,h]; rfl
  by_cases a : M.stack x.word (M.colIdx x)=0
  · simp [addr,pos,dataBit,row,init,see,inputs,h,a]
  by_cases b : M.stack x.word (M.colIdx x)=1 <;>
    simp [addr,pos,dataBit,row,init,see,inputs,h,a,b,symbol_none]

end Ver
end Tableau
end Uniform
