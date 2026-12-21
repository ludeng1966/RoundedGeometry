import WriterDecode

/-! Recover plan-control effects. A numerical merge always returns
a value. Its numerical payload is immaterial to the graph writer. -/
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

def empty (_w _q : Word) := done []

def mergeTail (_w q : Word) :=
  invoke (unpack (unpack q).2).1 (Engine.merge 0 false [])

def planning := readStart (fun w _ => boot w)
  (list [empty,scan,empty,groupPart,mergeTail,mergeTail,enterPart,descend,grid,empty])

def projectOp (σ : Bool) (i j : Nat) (w : Word) := advance σ (w.length+2) i j

def main (σ : Bool) (i j : Nat) (w q : Word) := projectOp σ i j w (planning w q)

theorem merge_effect (σ : Bool) (k i j : Nat) (t : Word) (u v : Nat) (b e : Bool) (x y : Word) :
    advance σ k i j (invoke t (Engine.merge u b x)) =
      advance σ k i j (invoke t (Engine.merge v e y)) := by
  simp only [advance,invoke,Engine.merge,labelKey,front_read];rfl

theorem planner (σ : Bool) (i j : Nat) :
    Matches (projectOp σ i j) (control false) (main σ i j) := by
  let f := projectOp σ i j
  let g := fun h : Fn => fun w q => f w (h w q)
  have p : Matches f Engine.entry (g (fun w _ => boot w)) := by
    apply matches_family;intro x;rfl
  have a : Matches f Engine.relay (g empty) := by
    apply matches_family;intro x;rfl
  have b : Matches f scanning (g scan) := by
    apply matches_family;intro x
    simp only [g,scan,numbers_ok]
  have c : Matches f (Engine.joining false) (g empty) := by
    apply matches_family;intro x;rfl
  have d : Matches f batching (g groupPart) := by
    apply matches_family;intro x
    simp only [g,group_part]
  have e : Matches f Engine.pending (g mergeTail) := by
    apply matches_family;intro x
    simp only [g,mergeTail,unpack_wrap,later]
    exact merge_effect ..
  have t : Matches f copying (g mergeTail) := by
    apply matches_family;intro x
    simp only [g,mergeTail,unpack_wrap]
    exact merge_effect ..
  have h : Matches f entering (g enterPart) := by
    apply matches_family;intro x
    simp only [g,enterPart,numbers_ok,(accepts_book x.book).2]
  have z : Matches f descending (g descend) := by
    apply matches_family;intro x
    simp only [g,descend,unpack_wrap,unary_len,numbers_ok,levels_ok _ (Block.lower _ _)]
  have l : Matches f gridding (g grid) := by
    apply matches_family;intro x
    simp only [g,grid,unpack_wrap,unary_len,numbers_ok,(accepts_book x.1.book).2]
  have r : Matches f concluding (g empty) := by
    apply matches_family;intro x;rfl
  have pair (T U : Return.Rule) (h k : Fn) (v : Matches f T (g h)) (u : Matches f U (g k)) :
      Matches f (Return.pair T U) (g (readPair h k)) := by
    have y := v.pair u
    intro w q a j
    rw [← y _ _ _ j]
    simp only [g,readPair];split <;> rfl
  have s : Matches f impossible (g (list [])) := fun _ _ _ e => False.elim e
  have u := pair _ _ _ _ a (pair _ _ _ _ b (pair _ _ _ _ c (pair _ _ _ _ d (pair _ _ _ _ e
    (pair _ _ _ _ t (pair _ _ _ _ h (pair _ _ _ _ z (pair _ _ _ _ l (pair _ _ _ _ r s)))))))))
  have v := p.start u
  intro w q a j
  apply Eq.trans _ (v _ _ _ j)
  unfold main planning readStart
  split <;> rfl

def request (σ : Bool) (w q : Word) :=
  let t := unpack q
  let z := numbers t.1
  main σ z.1 z.2 w t.2

theorem read_begin (σ : Bool) :
    Matches (fun _ => id) (beginAt σ) (request σ) := by
  apply matches_family;intro x
  simp only [request,unpack_wrap,numbers_ok,id]
  exact planner σ _ _ _ _ _ x.1.allowed

end Interpreter
end Writer
end Uniform
