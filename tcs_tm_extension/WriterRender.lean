import WriterInterpret

/-! A runnable producer of the exact graph tape. The recursion counter
is a coarse bound computable from the anchor size alone. On a long
run it stops as soon as its frame stack is empty. -/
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
namespace Interpreter
variable {β : Type} {d : Word} {F₁ F₂ : Word → Word → Action}
variable {S₁ S₂ : Return.Rule} {project : Word → Action → Action}
variable {V : Type} {src command : V → Word} {act : V → Action}

theorem run (e : Spool.Trace (Writer.table false) (Writer.table true) d k q y z₁ z₂ n)
    (r : List Word) (t : Nat) (l : n≤t) :
    ∃ j, t≤j+n ∧ execute d t q r z₁.reverse=resume d j y r z₂ := by
  induction e generalizing r t with
  | leaf _ a b =>
    cases t with
    | zero => omega
    | succ t => exact ⟨t,Nat.le_refl _,run_leaf a b t r _⟩
  | @call q y w u f v v' v'' z n m _ a b _ _ left right =>
    cases t with
    | zero => omega
    | succ t =>
      obtain ⟨j,h,e⟩ := left (f::r) t (by omega)
      obtain ⟨i,g,p⟩ := right r j (by omega)
      exact ⟨i,by omega,(run_call a b _ _ _).trans (e.trans p)⟩
  | more _ h ih =>
    obtain ⟨j,g,a⟩ := ih r t (Nat.le_trans h l)
    exact ⟨j,by omega,a⟩

def fuel (w : Word) := if valid w then 16*(1+2*H (Engine.read w))+7 else 1

theorem fuel_ok (w : Word) : effort w ≤ fuel w := by
  unfold effort fuel
  split
  · have h := (plan_spec (Engine.read w)).2
    unfold nodeLimit at h;dsimp only at h
    omega
  exact Nat.le_refl _

def render (w : Word) := execute w (fuel w) [] [] []

theorem render_ok (w : Word) : render w = some ([],stream w) := by
  obtain ⟨j,_,e⟩ := run (total w) [] _ (fuel_ok w)
  exact e

def graph (w : Word) : Option Word :=
  if valid w then (render w).map Prod.snd else none

theorem graph_ok (w : Word) : graph w=circuitStream w := by
  rw [graph,render_ok]
  cases h : valid w with
  | false =>
    rw [circuitStream,(circuit_reject _).mpr (Engine.rejected h)]
    rfl
  | true =>
    have s := (saved ⟨w,Engine.read w,(valid_read h).1,(valid_read h).2⟩).1
    exact s.symm

def produce (w : Word) : Word :=
  match graph w with
  | none => Writer.failure
  | some v =>
    let I := Engine.read w
    let r := Graph.read (w.length+2) v
    let reply := fun σ => Border.output (replay I σ r)
    TM.wrap (TM.wrap (reply false) (reply true)) v

theorem produce_ok (w : Word) : produce w=Writer.answer w := by
  rw [produce,graph_ok]
  cases h : valid w with
  | false =>
    rw [circuitStream,(circuit_reject _).mpr (Engine.rejected h),
      (Writer.reject w).mpr (Engine.rejected h)]
    rfl
  | true =>
    let b : Book := ⟨w,Engine.read w,(valid_read h).1,(valid_read h).2⟩
    obtain ⟨a,_,e⟩ := saved b
    change circuitStream w=some (stream w) at a
    change Graph.read (w.length+2) (stream w)=circuit (Engine.read w) at e
    rw [a];dsimp only
    rw [e,replay_ok b.ok,replay_ok b.ok,Writer.answer]
    exact congrArg (fun z => TM.wrap z (stream w)) (both_ok b).symm

end Interpreter
end Writer
end Uniform
