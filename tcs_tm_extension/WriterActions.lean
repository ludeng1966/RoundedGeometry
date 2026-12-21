import WriterCodes

/-! Continuations of the streaming transducer. A direct join uses
one gate. A join across a marked seam emits two after its children. -/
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

structure Reply where
  i : Nat
  j : Nat
  a : Nat
  deriving Repr

def out (r : Reply) := summary r.i r.j r.a

structure Seen (E : Env X) (r : X → Reply) : Prop where
  cards : Binary E (fun x => (r x).i)
  pos : Binary E (fun x => (r x).j)
  ref : Binary E (fun x => (r x).a)

theorem seen {r : X → Reply} (h : Calc E (fun x => out (r x))) : Seen E r := by
  obtain ⟨i,j,a⟩ := (read_result (I:=fun x => (r x).i)
    (J:=fun x => (r x).j) (A:=fun x => (r x).a)).mp h
  exact ⟨i,j,a⟩

def beginAt (σ : Bool) := family (V:=Request (control false) × Nat × Nat)
  (fun x => x.1.data) (fun x => TM.wrap (coord x.2.1 x.2.2) x.1.query)
  (fun x => advance σ (x.1.data.length+2) x.2.1 x.2.2 x.1.action)

theorem begin_quick (σ : Bool) : Quick (beginAt σ) := by
  apply family_quick
  intro X E x w p
  obtain ⟨c,q⟩ := TM.split_wrap (u:=fun y => coord (x y).2.1 (x y).2.2)
    (v:=fun y => (x y).1.query) p
  obtain ⟨i,j⟩ := (coordinates (f:=fun y => (x y).2.1) (g:=fun y => (x y).2.2)).mp c
  exact advance_fast σ (w.length.add (.const 2)) i j
    (control_quick false (fun y => (x y).1.allowed) w q)

def plain (σ : Bool) (k a : Nat) (r : Reply) :=
  select σ (done (summary (r.i+1) r.j (r.i+1))) (Graph.encode k (.combine a r.a))

def joining (σ : Bool) := family (V:=Word × Nat × Reply) Prod.fst
  (fun x => TM.wrap (binary x.2.1) (out x.2.2))
  (fun x => plain σ (x.1.length+2) x.2.1 x.2.2)

theorem plain_quick (σ : Bool) : Quick (joining σ) := by
  apply family_quick
  intro X E x w p
  obtain ⟨n,v⟩ := TM.split_wrap (u:=fun y => binary (x y).2.1)
    (v:=fun y => out (x y).2.2) p
  have s := seen v
  have z := s.cards.add (.const 1)
  exact choose (.done (read_result.mpr ⟨z,s.pos,z⟩))
    (join (w.length.add (.const 2)) (number n) s.ref) σ

def bridge (σ : Bool) (k a b : Nat) (r : Reply) :=
  select σ (done (summary (r.i+2) r.j (r.i+2)))
    (Graph.encode k (.combine b r.a) ++ Graph.encode k (.combine a (r.i+1)))

def bridging (σ : Bool) := family (V:=Word × Nat × Nat × Reply) Prod.fst
  (fun x => TM.wrap (coord x.2.1 x.2.2.1) (out x.2.2.2))
  (fun x => bridge σ (x.1.length+2) x.2.1 x.2.2.1 x.2.2.2)

theorem bridge_quick (σ : Bool) : Quick (bridging σ) := by
  apply family_quick
  intro X E x w p
  obtain ⟨c,v⟩ := TM.split_wrap (u:=fun y => coord (x y).2.1 (x y).2.2.1)
    (v:=fun y => out (x y).2.2.2) p
  obtain ⟨a,b⟩ := (coordinates (f:=fun y => (x y).2.1) (g:=fun y => (x y).2.2.1)).mp c
  have s := seen v
  have z := s.cards.add (.const 2)
  have k := w.length.add (.const 2)
  exact choose (.done (read_result.mpr ⟨z,s.pos,z⟩))
    ((join k b s.ref).append (join k a (s.cards.add (.const 1)))) σ

def marked (σ : Bool) (k : Nat) (b : Bool) (t : Word) (r : Reply) :=
  if b then
    select σ (invoke (job (r.i+1) (r.j+1) t) (doubleJoin r.a (r.i+1)))
      (Graph.encode k (.load r.j))
  else select σ (invoke (job r.i r.j t) (doubleJoin r.a 0)) []

def marking (σ : Bool) := family (V:=Word × Bool × Word × Reply) Prod.fst
  (fun x => x.2.1::TM.wrap x.2.2.1 (out x.2.2.2))
  (fun x => marked σ (x.1.length+2) x.2.1 x.2.2.1 x.2.2.2)

theorem marked_quick (σ : Bool) : Quick (marking σ) := by
  apply family_quick
  intro X E x w p
  obtain ⟨t,v⟩ := TM.split_wrap (u:=fun y => (x y).2.2.1)
    (v:=fun y => out (x y).2.2.2) p.tail
  have s := seen v
  have z := s.cards.add (.const 1)
  have k := w.length.add (.const 2)
  have a := choose (.invoke (job_fast z (s.pos.add (.const 1)) t)
    (double_fast s.ref z)) (load k s.pos) σ
  have b := choose (.invoke (job_fast s.cards s.pos t)
    (double_fast s.ref (.const 0))) (.nil _) σ
  exact Written.choose (p.head false) a b

end Writer
end Uniform
