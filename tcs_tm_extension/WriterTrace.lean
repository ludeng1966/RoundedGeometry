import WriterBounds

/-! Inductive writer execution. Endpoints carry the exact stream, not
just its length or a decoded value. -/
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

abbrev Trace (s : Book) (q y v z : Word) (n : Nat) :=
  Spool.Trace (table false) (table true) s.word (capacity s.word) q y v z n

theorem Fires.leaf (a : Fires s.word q (done y) z) (b : Short s q) (v : Word) :
    Trace s q y v (v++z) 1 :=
  .leaf b a.1 a.2

theorem Fires.silent (a : Fires s.word q (done y) []) (b : Short s q) (v : Word) :
    Trace s q y v v 1 := by simpa only [List.append_nil] using a.leaf b v

theorem Fires.call {u f : Word} (a : Fires s.word q (invoke u f) z)
    (b : Short s q) (l : Trace s u u₀ (v₀++z) v₁ n) (r : Trace s (f++u₀) y v₁ v₂ m) :
    Trace s q y v₀ v₂ (n+m+1) :=
  .call b a.1 a.2 l r

theorem Fires.invokeOnly {u f : Word} (a : Fires s.word q (invoke u f) [])
    (b : Short s q) (l : Trace s u u₀ v₀ v₁ n) (r : Trace s (f++u₀) y v₁ v₂ m) :
    Trace s q y v₀ v₂ (n+m+1) :=
  a.call b (by simpa only [List.append_nil] using l) r

theorem Cursor.load_stream (c : Cursor) (s : Book) :
    c.leaf.stream s = c.stream s ++ Graph.encode (s.word.length+2) (.load c.pos) :=
  write_push ..

theorem Cursor.add_stream (c : Cursor) (s : Book) (j : Nat) :
    (c.add j).stream s = c.stream s ++ Graph.encode (s.word.length+2) (.combine j c.addr) :=
  write_push ..

theorem Cursor.copy_stream (c : Cursor) (s : Book) (j : Nat) (t : Schedule) :
    (c.copies j t).stream s = c.stream s ++ pushes (s.word.length+2) c.code.size c.addr t :=
  pushes_write ..

theorem add_one (a : Good s c) (b : Good s l) :
    Trace s (singleJoin c.addr++l.msg) (l.add c.addr).msg (l.stream s) ((l.add c.addr).stream s) 1 := by
  rw [add_stream]
  have p : Fires s.word (singleJoin c.addr++l.msg) (done (l.add c.addr).msg)
      (Graph.encode (s.word.length+2) (.combine c.addr l.addr)) := by
    simpa only [Cursor.msg,Cursor.info,Cursor.add,Array.size_push,out] using
      joined s.word c.addr l.info
  exact p.leaf (single_width a b) _

theorem add_two (a : Good s c) (b : Good s l) (d : Good s r₁) :
    let ans := (r₁.add l.addr).add c.addr
    Trace s (doubleJoin c.addr l.addr++r₁.msg) ans.msg (r₁.stream s) (ans.stream s) 1 := by
  dsimp only
  rw [add_stream,add_stream,List.append_assoc]
  have p : Fires s.word (doubleJoin c.addr l.addr++r₁.msg)
      (done ((r₁.add l.addr).add c.addr).msg)
      (Graph.encode (s.word.length+2) (.combine l.addr r₁.addr) ++
       Graph.encode (s.word.length+2) (.combine c.addr (r₁.code.size+1))) := by
    simpa only [Cursor.msg,Cursor.info,Cursor.add,Array.size_push,out] using
      bridged s.word c.addr l.addr r₁.info
  exact p.leaf (double_width a b d) _

def Draw (s : Book) (q : Word) (p : Plan α₁) (n : Nat) :=
  Engine.Fits s q ∧ ∀ c : Cursor, Room s c p →
    Trace s (c.task q) (c.run p).msg (c.stream s) ((c.run p).stream s) n

theorem Draw.more (h : Draw s q p n) (e : n≤m) : Draw s q p m :=
  ⟨h.1,fun c a => (h.2 c a).more e⟩

theorem blank (b : Engine.Fits s q) (h : control false s.word q (done y)) :
    Draw s q (α₁:=α₁) .empty 1 := by
  refine ⟨b,fun c a => ?_⟩
  exact (vacant h c.code.size c.pos).silent (job_width a b) _

theorem Draw.relay (b : Engine.Fits s q) (h : control false s.word q (invoke y echo))
    (v : Draw s y p n) : Draw s q p (n+1+1) := by
  refine ⟨b,fun c a => ?_⟩
  have j := (keep_step s.word (c.run p).msg).silent (keep_width a.result) ((c.run p).stream s)
  exact (Writer.relay h c.code.size c.pos).invokeOnly (job_width a b) (v.2 c a) j

theorem Draw.load (b : Engine.Fits s q)
    (h : control false s.word q (invoke y (Engine.merge a₀ true z)))
    (v : Draw s y p n) (t : α₁) : Draw s q (.join (.seam t) p) (n+1+1) := by
  refine ⟨b,fun c a => ?_⟩
  have j := add_one a.left.result a.right.result
  have u := v.2 _ a.right
  rw [run_leaf,load_stream] at u
  rw [run_join,run_leaf]
  simp only [task,Cursor.leaf,Array.size_push] at u
  exact (sweep h c.code.size c.pos).call (v₀:=c.stream s) (job_width a b) u j

end Writer
end Uniform
