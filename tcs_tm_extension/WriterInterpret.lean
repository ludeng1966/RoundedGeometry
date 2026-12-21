import WriterRead

/-! No graph or plan is supplied to the interpreter. Its complete
state consists of the input, a short command, a frame stack and the
already emitted prefix in reverse order. -/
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

def short (σ : Bool) (w q : Word) :=
  let z := unpack q
  plain σ (w.length+2) (val z.1) (reply z.2)

def between (σ : Bool) (w q : Word) :=
  let z := unpack q.tail
  marked σ (w.length+2) (q.headD false) z.1 (reply z.2)

def long (σ : Bool) (w q : Word) :=
  let z := unpack q
  let x := numbers z.1
  bridge σ (w.length+2) x.1 x.2 (reply z.2)

def many (σ : Bool) (w q : Word) :=
  let z := unpack q
  let x := numbers z.1
  let y := unpack z.2
  repeated σ (w.length+2) (Guards.steps (H (Engine.read w))) x.1 x.2 y.1 (reply y.2)

def commandAt (σ : Bool) := readStart (fun w _ => launch σ w) (list
  [request σ,fun _ q => select σ (done q) [],short σ,between σ,long σ,many σ,empty])

theorem command_ok (σ : Bool) :
    Matches (fun _ => id) (Writer.table σ) (commandAt σ) := by
  apply Matches.start
  · apply matches_family;intro x;rfl
  apply Matches.pair (read_begin σ)
  apply Matches.pair
  · apply matches_family;intro x;rfl
  apply Matches.pair
  · apply matches_family;intro x
    simp only [short,unpack_wrap,binary_ok,reply_ok,id]
  apply Matches.pair
  · apply matches_family;intro x
    simp only [between,unpack_wrap,List.tail_cons,List.headD_cons,reply_ok,id]
  apply Matches.pair
  · apply matches_family;intro x
    simp only [long,unpack_wrap,numbers_ok,reply_ok,id]
  apply Matches.pair
  · apply matches_family;intro x
    simp only [many,unpack_wrap,numbers_ok,reply_ok,id,(accepts_book x.1).2]
  apply Matches.pair _ (last _)
  apply matches_family;intro x;rfl

abbrev Result := Option (Word × Word)

def execute (w : Word) : Nat → Word → List Word → Word → Result
  | 0,_,_,_ => none
  | k+1,q,r,v =>
    let a := commandAt false w q
    let z := (commandAt true w q).target
    let t := z.reverse++v
    if a.call then execute w k a.target (a.frame::r) t
    else match r with
      | [] => some (a.target,t.reverse)
      | b::bs => execute w k (b++a.target) bs t

def resume (w : Word) (k : Nat) (y : Word) (r : List Word) (v : Word) :=
  match r with
  | [] => some (y,v)
  | b::bs => execute w k (b++y) bs v.reverse

theorem run_leaf (h : Writer.table false d q (done y))
    (a : Writer.table true d q (done z)) (k : Nat) (r : List Word) (v : Word) :
    execute d (k+1) q r v.reverse=resume d k y r (v++z) := by
  rw [execute.eq_def]
  dsimp only
  rw [command_ok false _ _ _ h,command_ok true _ _ _ a]
  cases r <;> simp [resume,done]

theorem run_call (h : Writer.table false d q (invoke z₁ z₂))
    (a : Writer.table true d q (done z)) (k : Nat) (r : List Word) (v : Word) :
    execute d (k+1) q r v.reverse=execute d k z₁ (z₂::r) (v++z).reverse := by
  rw [execute.eq_def]
  dsimp only
  rw [command_ok false _ _ _ h,command_ok true _ _ _ a]
  simp [invoke,done]

end Interpreter
end Writer
end Uniform
