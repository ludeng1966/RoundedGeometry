import WriterCursor

/-! The stack machine does not receive the growing graph. All queries
are bounded by a polynomial in the original word length alone. -/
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
open Cursor
variable {c l r₁ r₂ : Cursor}

def capacity (w : Word) := 12 * (Engine.capacity w + w.length + 10)

theorem capacity_small : Small List.length capacity :=
  (Small.const 12).mul ((Engine.capacity_small.add (Small.base _)).add (.const 10))

def Short (s : Book) (q : Word) := q.length ≤ capacity s.word

theorem Cursor.Good.width (h : Good s c) : c.msg.length ≤ 5*s.word.length+17 := by
  have u := binary_bound (k:=s.word.length+2) h.size
  have v := binary_bound (k:=s.word.length+2) h.offset
  have w := binary_bound (k:=s.word.length+2) h.ref
  simp only [msg,out,info,summary,coord,TM.wrap,List.length_append,header_length]
  omega

theorem job_width (h : Room s c p) (a : Fits s q) : Short s (c.task q) := by
  have u := binary_bound (k:=s.word.length+2) (n:=c.code.size)
    (Nat.lt_of_le_of_lt (Nat.le_add_right ..) h.size)
  have v := binary_bound (k:=s.word.length+2) (n:=c.pos)
    (Nat.lt_of_le_of_lt (Nat.le_add_right ..) h.offset)
  unfold Engine.Fits at a
  simp only [Short,capacity,task,job,coord,TM.wrap,List.length_append,header_length]
  omega

theorem keep_width (h : Good s c) : Short s (keep++c.msg) := by
  have := h.width
  simp only [Short,capacity,keep,List.length_append,header_length];omega

theorem discard_width (h : Good s c) : Short s (discard++c.msg) := by
  have := h.width
  simp only [Short,capacity,discard,List.length_append,header_length];omega

theorem single_width (a : Good s c) (b : Good s l) : Short s (singleJoin c.addr++l.msg) := by
  have := b.width
  have := binary_bound (k:=s.word.length+2) a.ref
  simp only [Short,capacity,singleJoin,TM.wrap,List.length_append,header_length,List.length_nil]
  omega

theorem double_width (a : Good s c) (b : Good s l) (d : Good s r₁) :
    Short s (doubleJoin c.addr l.addr++r₁.msg) := by
  have := d.width
  have := binary_bound (k:=s.word.length+2) a.ref
  have := binary_bound (k:=s.word.length+2) b.ref
  simp only [Short,capacity,doubleJoin,coord,TM.wrap,List.length_append,header_length,List.length_nil]
  omega

theorem cross_width (h : Fits s q) (a : Good s c) (b : Bool) :
    Short s (cross b q++c.msg) := by
  have := a.width
  unfold Engine.Fits at h
  simp only [Short,capacity,cross,TM.wrap,List.length_append,header_length,List.length_nil,
    List.length_cons]
  omega

theorem repeat_width (h : Fits s q) (a : Good s c) (j : Nat)
    (hj : j≤c.pos) (hm : m≤H s.obj) : Short s (repeatAt j m q++c.msg) := by
  have := a.width
  have := binary_bound (k:=s.word.length+2) (Nat.lt_of_le_of_lt hj a.offset)
  have := binary_bound (Nat.lt_of_le_of_lt hm (Cost.y_bound s.decoded s.ok).1)
  unfold Engine.Fits at h
  simp only [Short,capacity,repeatAt,coord,TM.wrap,List.length_append,header_length,List.length_nil]
  omega

end Writer
end Uniform
