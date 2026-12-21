import WriterTrace

/-! The grouping rule optionally writes the marked seam between its
children. The powering rule uses only a local bit loop and the root
reference returned by the child at the first period. -/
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

def mark (b : Bool) (x : α₁) : Plan α₁ := if b then .seam x else .empty

theorem crossing (x : α₁) (b : Bool) (t : Word) (l : Cursor) (w : Word) :
    Fires w (cross b t++l.msg) (invoke ((l.run (mark b x)).task t)
      (doubleJoin l.addr (l.run (mark b x)).addr))
      (if b then Graph.encode (w.length+2) (.load l.pos) else []) := by
  apply fires;intro σ
  cases b
  · exact crossed σ w false t l.info
  simp only [mark,ite_true,run_leaf,task,Cursor.leaf,Array.size_push]
  exact crossed σ w true t l.info

theorem marked_stream (x : α₁) (b : Bool) (l : Cursor) (s : Book) :
    (l.run (mark b x)).stream s = l.stream s ++
      (if b then Graph.encode (s.word.length+2) (.load l.pos) else []) := by
  cases b
  · simp only [Bool.false_eq_true,↓reduceIte,List.append_nil];rfl
  exact load_stream ..

theorem Draw.group (w : Engine.Fits s q)
    (h : control false s.word q (invoke y (afterFirst r₀ z)))
    (a : Draw s y p n) (b : Draw s z q₁ m) (x : α₁) :
    Draw s q (.join p (.join (mark r₀.next x) q₁)) (n+(m+1+1)+1) := by
  refine ⟨w,fun c r => ?_⟩
  have l := a.2 _ r.left
  have t := b.2 _ r.right.right
  have j := add_two r.left.result r.right.left.result r.right.right.result
  have u := crossing x r₀.next z (c.run p) s.word
  rw [marked_stream] at t
  have z₁ := u.call (v₀:=(c.run p).stream s) (cross_width b.1 r.left.result r₀.next) t j
  rw [run_join,run_join]
  exact (grouping h c.code.size c.pos).invokeOnly (job_width r w) l z₁

theorem power_action (s : Book) (t : Word) (l : Cursor) (j m : Nat)
    (k : m≤H s.obj) :
    let c := DAG.binary (Guards.steps (H s.obj)) m
    Fires s.word (repeatAt j m t ++ l.msg)
      (invoke ((l.copies j c).task t) (singleJoin (l.copies j c).addr))
      (pushes (s.word.length+2) l.code.size l.addr c) := by
  have e : m < 2^Guards.steps (H s.obj) := Nat.lt_of_le_of_lt k Nat.lt_log2_self
  simp only [Cursor.copies,task,tip_eq,Graph.powers_size,Graph.binary_factor e]
  exact powered s j m t l.info

theorem Draw.repeat (w : Engine.Fits s q)
    (h : control false s.word q (invoke y (powerUp i z))) (k : i≤H s.obj)
    (a : Draw s y p n) (b : Draw s z q₁ m) :
    Draw s q (.join (.share p (DAG.binary (Guards.steps (H s.obj)) i)) q₁)
      (n+(m+1+1)+1) := by
  refine ⟨w,fun c r => ?_⟩
  have u := a.2 _ r.left.base
  have t := b.2 _ r.right
  have j := add_one r.left.result r.right.result
  have e : c.pos ≤ (c.run p).pos := by rw [run_pos];omega
  have g := power_action s z (c.run p) c.pos i k
  have f := r.left.kept
  rw [Graph.Retained] at f
  rw [run_share _ _ _ f.2,copy_stream] at t
  rw [run_share _ _ _ f.2] at j
  have v := g.call (v₀:=(c.run p).stream s) (repeat_width b.1 r.left.base.result c.pos e k) t j
  rw [run_join,run_share _ _ _ f.2]
  exact (shared h c.code.size c.pos).invokeOnly (job_width r w) u v

end Writer
end Uniform
