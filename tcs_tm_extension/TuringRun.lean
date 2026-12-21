import TuringTotal

/-! Finite-table interpreter. Each time step materializes the finite
tuple of tapes reachable by this program. No semantic assumption
on the input or the clock is needed. -/
namespace Uniform
open Counting
variable {X Y Z : Type} {μ : X → Nat} {f g h : X → Nat} {m n k i j : Nat}
variable {E : Env X} {G : Env Y} {F : Env Z} {r : Y → X}
variable {u v w : X → Word} {x : X} {s : Bank}
variable {a b : X → Bool}
open Wiring.Rows
variable {A B : Type} {enc : A → Word} {src : B → Word} {r₁ r₂ : A → Nat}
namespace TM
variable {p : Program} {t : Tape} {a : Action} {r₀ : Store} {b : Bool} {prog : Machine}

abbrev Record (α : Type) := Nat × List α
abbrev Wide (α : Type) := Nat × (Nat → α)
variable {α : Type}

def lay (n : Nat) (s : Wide α) : Record α := (s.1,(List.range n).map s.2)
def view (d : α) (s : Record α) : Wide α := (s.1,fun i => s.2[i]?.getD d)
def table (n : Nat) (d : α) (f : Wide α → Wide α) : Nat → Record α → Record α
  | 0,s => s
  | k+1,s => table n d f k (lay n (f (view d s)))

def FiniteAt (n : Nat) (d : α) (s : Wide α) := ∀ i, n ≤ i → s.2 i=d

theorem restore {s : Wide α} {d : α} (a : FiniteAt n d s) : view d (lay n s)=s := by
  apply Prod.ext
  · rfl
  funext i
  by_cases h : i<n
  · simp [view,lay,h]
  simp [view,lay,h,a i (by omega)]

theorem table_step (n : Nat) (d : α) (f : Wide α → Wide α) (k : Nat) (s : Record α) :
    table n d f (k+1) s = lay n (f (view d (table n d f k s))) := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    rw [table,ih]
    conv => rhs;rw [table]

theorem table_sound {d : α} {f : Wide α → Wide α} {R : Nat → Wide α}
    (init : FiniteAt n d (R 0)) (h : ∀ s, FiniteAt n d s → FiniteAt n d (f s))
    (a : ∀ i, R (i+1)=f (R i)) (k : Nat) :
    view d (table n d f k (lay n (R 0))) = R k := by
  have g : ∀ k, FiniteAt n d (R k) := by
    intro j
    induction j with
    | zero => exact init
    | succ j t => rw [a];exact h _ t
  induction k with
  | zero => exact restore init
  | succ k ih =>
    rw [table_step,ih,← a,restore (g _)]

theorem blank_input (x w : Word) (i : Nat) (b : 2 ≤ i) : inputs x w i=[] := by
  simp [inputs,show i≠0 by omega,show i≠1 by omega]

def readForward (p : Program) (k : Nat) (x w : Word) : Tape :=
  let s := table (tapes p) (Tape.start []) (step p) k (lay (tapes p) (initial x w))
  (view (Tape.start []) s).2 2

def stackForward (p : Machine) (k : Nat) (x w : Word) : Word :=
  let n := Tableau.tapes p
  let s := table n [] (Uniform.step p) k (lay n (0,inputs x w))
  (view [] s).2 2

theorem tm_stays (p : Program) (s : State) (h : FiniteAt (tapes p) (Tape.start []) s) :
    FiniteAt (tapes p) (Tape.start []) (step p s) := by
  intro i hi
  rw [step]
  cases u : p[s.1]? with
  | none => exact h i hi
  | some a =>
    have t := (rule_bound (List.mem_of_getElem? u) none).1
    simp [Rule.fire,change,show i≠a.tape by omega,h i hi]

theorem stack_stays (p : Machine) (s : Conf) (h : FiniteAt (Tableau.tapes p) [] s) :
    FiniteAt (Tableau.tapes p) [] (Uniform.step p s) := by
  intro i hi
  rw [Uniform.step]
  cases u : p[s.1]? with
  | none => exact h i hi
  | some a =>
    have t := Tableau.tape_bound (List.mem_of_getElem? u)
    cases a with
    | test => exact h i hi
    | move a _ =>
      cases a with
      | skip => exact h i hi
      | pop j | push j _ =>
        change j<Tableau.tapes p at t
        simp [Inst.next,Move.act,show i≠j by omega,h i hi]

theorem read_forward (p : Program) (k : Nat) (x w : Word) :
    readForward p k x w = result p k x w := by
  have b : FiniteAt (tapes p) (Tape.start []) (initial x w) := by
    intro i h;unfold tapes at h
    exact congrArg Tape.start (blank_input x w i (by omega))
  have a := table_sound (R:=fun t => steps p t (initial x w)) b (tm_stays p) (fun _ => rfl) k
  exact congrArg (fun s => s.2 2) a

theorem stack_forward (p : Machine) (k : Nat) (x w : Word) :
    stackForward p k x w = readOut p k x w := by
  have b : FiniteAt (Tableau.tapes p) [] (0,inputs x w) := by
    intro i h;unfold Tableau.tapes at h
    exact blank_input x w i (by omega)
  have a := table_sound (R:=fun t => Uniform.steps p t (0,inputs x w))
    b (stack_stays p) (fun _ => rfl) k
  exact congrArg (fun s => s.2 2) a

end TM
end Uniform
