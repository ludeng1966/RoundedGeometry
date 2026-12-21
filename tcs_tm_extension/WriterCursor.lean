import WriterStep

/-! The table in a cursor is a mathematical invariant, never passed
as a command. The program gets only its size, the next seam offset,
and (on return) the address of the last root. -/
namespace Uniform
open Counting
variable {X Y Z : Type} {μ : X → Nat} {f g h : X → Nat} {m n k i j : Nat}
variable {E : Env X} {G : Env Y} {F : Env Z} {r : Y → X}
variable {u v w : X → Word} {x : X} {s : Bank}
variable {a b : X → Bool}
open Unified.Rails.Endpoint RN Wiring.Phase Wiring.Phase.Guards Wiring.Phase.Guards.Front
open Return Uniform.Rail Uniform.Rail.Engine Wiring.Phase.Slices Input
namespace Writer
variable {K I J L M N A D : X → Nat} {T U : Graph.Table} {addr : Nat}
variable {q y z z₁ z₂ w₀ : Word} {α : X → Action} {B : X → Book} {s : Book}
variable {R : List Run} {pre : Word} {j₀ i₀ a₀ e₀ d₀ t₀ : Nat} {A₀ : List Nat}
variable {r₀ : Run} {σ : Bool} {α₀ : Action}
open DAG
variable {u₀ v₀ v₁ v₂ : Word} {α₁ : Type} {p q₁ : Plan α₁} {c₀ : Schedule}

structure Cursor where
  code : Graph.Table
  pos : Nat
  addr : Nat

namespace Cursor
variable {c r : Cursor}

def start : Cursor := ⟨#[],0,0⟩
def info (c : Cursor) : Reply := ⟨c.code.size,c.pos,c.addr⟩
def msg (c : Cursor) := out c.info
def stream (c : Cursor) (s : Book) := Graph.write (s.word.length+2) c.code
def task (c : Cursor) (q : Word) := job c.code.size c.pos q
def reset (c : Cursor) : Cursor := ⟨c.code,c.pos,0⟩
def leaf (c : Cursor) : Cursor := ⟨c.code.push (.load c.pos),c.pos+1,c.code.size+1⟩
def add (c : Cursor) (a : Nat) : Cursor := ⟨c.code.push (.combine a c.addr),c.pos,c.code.size+1⟩
def copies (r : Cursor) (j : Nat) (t : Schedule) : Cursor :=
  let u := Graph.powers r.code r.addr t
  ⟨u.code,j+factor t*(r.pos-j),u.addr⟩

def run (c : Cursor) (p : Plan α₁) : Cursor :=
  let l := Graph.layout c.code c.pos p
  ⟨l.root.code,c.pos+l.span,l.root.addr⟩

theorem run_empty (c : Cursor) : c.run (α₁:=α₁) .empty=c.reset := rfl
theorem run_leaf (c : Cursor) (l : α₁) : c.run (.seam l)=c.leaf := rfl

theorem run_join (c : Cursor) (p q : Plan α₁) :
    c.run (.join p q) = ((c.run p).run q).add (c.run p).addr := by
  simp only [run,Graph.layout,add,Graph.append,Nat.add_assoc]

theorem run_share (c : Cursor) (p : Plan α₁) (t : Schedule) (h : factor t≠0) :
    c.run (.share p t) = (c.run p).copies c.pos t := by
  simp only [run,Graph.layout,ite_eq_right h,copies,Nat.add_sub_cancel_left]

theorem run_size (c : Cursor) (h : Graph.Retained p) :
    (c.run p).code.size=c.code.size+p.cost :=
  Graph.layout_size h _ _

theorem run_pos (c : Cursor) (p : Plan α₁) :
    (c.run p).pos=c.pos+p.trace.length := by rw [run];simp only [Graph.layout_span]

theorem run_addr (c : Cursor) (p : Plan α₁) :
    (c.run p).addr ≤ (c.run p).code.size := by
  cases p with
  | empty => exact Nat.zero_le _
  | seam _ => simp [run_leaf,leaf]
  | join v t => simp only [run_join,add,Array.size_push,Nat.le_refl]
  | share p t =>
    by_cases h : factor t=0
    · simp [run,Graph.layout,h,Graph.skip]
    rw [run_share c p t h]
    simp only [copies,tip_eq,Graph.powers_size,tip]
    split <;> omega

def limit (s : Book) := 2^(s.word.length+2)
structure Good (s : Book) (c : Cursor) : Prop where
  size : c.code.size < limit s
  offset : c.pos < limit s
  ref : c.addr < limit s

structure Room (s : Book) (c : Cursor) (p : Plan α₁) : Prop where
  kept : Graph.Retained p
  size : c.code.size+p.cost < limit s
  offset : c.pos+p.trace.length < limit s

theorem Room.result (a : Room s c p) : Good s (c.run p) := by
  have h := a.size
  rw [← c.run_size a.kept] at h
  exact ⟨h,by rw [run_pos];exact a.offset,Nat.lt_of_le_of_lt (run_addr ..) h⟩

theorem Room.left (a : Room s c (.join p q₁)) : Room s c p := by
  obtain ⟨r,x,y⟩ := a
  rw [Graph.Retained] at r
  rw [Plan.cost] at x
  rw [Plan.trace,List.length_append] at y
  exact ⟨r.1,by omega,by omega⟩

theorem Room.right (a : Room s c (.join p q₁)) : Room s (c.run p) q₁ := by
  obtain ⟨r,x,y⟩ := a
  rw [Graph.Retained] at r
  rw [Plan.cost] at x
  rw [Plan.trace,List.length_append] at y
  exact ⟨r.2,by rw [run_size c r.1];omega,by rw [run_pos];omega⟩

theorem Room.base (a : Room s c (.share p c₀)) : Room s c p := by
  obtain ⟨r,x,y⟩ := a
  rw [Graph.Retained] at r
  rw [Plan.cost] at x
  rw [Plan.trace,expansion,copy_size] at y
  have := Nat.le_mul_of_pos_left p.trace.length (Nat.pos_of_ne_zero r.2)
  exact ⟨r.1,by omega,by omega⟩

theorem root (s : Book) : Room s start (plan s.obj) := by
  obtain ⟨a,b⟩ := circuit_bits s.decoded s.ok
  rw [circuit_size] at a
  refine ⟨retained _,?_,?_⟩
  · simpa [start,limit] using a
  simpa [start,limit,(plan_spec s.obj).1,word_length] using b

end Cursor
end Writer
end Uniform
