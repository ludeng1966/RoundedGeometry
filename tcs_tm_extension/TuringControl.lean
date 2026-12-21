import ChainBarrier

/-! Deterministic multitape machines. Each state addresses a fixed
tape and branches on its scanned symbol (blank, zero, one). A step
writes and moves by at most one position. Zippers include visited
blanks, use bi-infinite blank extension, and start at the first cell.
There is no instruction oracle and no dynamic tape addressing. -/
namespace Uniform
open Counting
variable {X Y Z : Type} {μ : X → Nat} {f g h : X → Nat} {m n k i j : Nat}
variable {E : Env X} {G : Env Y} {F : Env Z} {r : Y → X}
variable {u v w : X → Word} {x : X} {s : Bank}
variable {a b : X → Bool}
open Wiring.Rows
variable {A B : Type} {enc : A → Word} {src : B → Word} {r₁ r₂ : A → Nat}
namespace TM

abbrev Sym := Option Bool

structure Tape where
  left : List Sym
  right : List Sym
  deriving Repr, DecidableEq

def Tape.read (a : Tape) : Sym := a.right.headD none
def Tape.output (a : Tape) : Word := (a.right.takeWhile Option.isSome).map (fun x => x.getD false)
def Tape.start (w : Word) : Tape := ⟨[],w.map some⟩
def Tape.area (a : Tape) := a.left.length+a.right.length

inductive Dir where
  | stay
  | left
  | right
  deriving Repr, DecidableEq

structure Action where
  write : Sym
  dir : Dir
  dest : Nat

def Tape.apply (a : Tape) (c : Action) : Tape :=
  match c.dir with
  | .stay => ⟨a.left,c.write::a.right.tail⟩
  | .left => ⟨a.left.tail,a.left.headD none::c.write::a.right.tail⟩
  | .right => ⟨c.write::a.left,a.right.tail⟩

structure Rule where
  tape : Nat
  delta : Sym → Action

abbrev Program := List Rule
abbrev Store := Nat → Tape
abbrev State := Nat × Store
def change (r : Store) (i : Nat) (a : Tape) : Store := fun j => if j=i then a else r j
def Rule.fire (p : Rule) (r : Store) : State :=
  let old := r p.tape
  let a := p.delta old.read
  (a.dest,change r p.tape (old.apply a))

def step (p : Program) (s : State) : State :=
  match p[s.1]? with
  | none => s
  | some a => a.fire s.2

def steps (p : Program) : Nat → State → State
  | 0,s => s
  | t+1,s => step p (steps p t s)

def initial (x w : Word) : State := (0,fun i => Tape.start (inputs x w i))
def result (p : Program) (t : Nat) (x w : Word) := (steps p t (initial x w)).2 2
def answer (p : Program) (t : Nat) (x w : Word) := (result p t x w).output
def accepts (p : Program) (t : Nat) (x w : Word) := (result p t x w).read.getD false

def paths (p : Program) (q t : Nat → Nat) (x : Word) :=
  count (q x.length) fun v => accepts p (t x.length) x (pack (q x.length) v)

def Sharp (enc : A → Word) (f : A → Nat) :=
  ∃ (p : Program) (q t : Nat → Nat), Poly q ∧ Poly t ∧ ∀ x, paths p q t (enc x) = f x

def Gap (enc : A → Word) (f : A → Int) :=
  ∃ u v, Sharp enc u ∧ Sharp enc v ∧ ∀ x, (u x : Int) - v x = f x

def NP (L : Word → Prop) := ∃ f, Sharp id f ∧ ∀ x, L x ↔ 0 < f x
def SPP (L : Word → Prop) :=
  ∃ f, Gap id f ∧ ∀ x, (L x → f x = 1) ∧ (¬ L x → f x = 0)

def Computes (enc : A → Word) (out : A → Word) :=
  ∃ (p : Program) (t : Nat → Nat), Poly t ∧ ∀ x, answer p (t (enc x).length) (enc x) [] = out x

def Answers (enc : A → Word) (post : A → Nat → Nat) :=
  ∃ (p : Program) (t : Nat → Nat), Poly t ∧ ∀ x w,
    answer p (t ((enc x).length+w.length)) (enc x) w = binary (post x (val w))

def Metric (enc : A → Word) (src : B → Word) (counter : B → Nat) (f : A → Nat) :=
  ∃ (g : A → B) (d : A → Nat → Nat),
    Computes enc (fun x => src (g x)) ∧ Answers enc d ∧
    Small (fun x => (enc x).length) (fun x => (binary (counter (g x))).length) ∧
    ∀ x, d x (counter (g x)) = f x

theorem Tape.area_le (t : Tape) (a : Action) : (t.apply a).area ≤ t.area+2 := by
  cases q : a.dir <;> simp [Tape.apply,q,area] <;> omega

theorem step_space (p : Program) (s : State) (i : Nat) :
    ((step p s).2 i).area ≤ (s.2 i).area+2 := by
  unfold step
  cases p[s.1]? with
  | none => exact Nat.le_add_right ..
  | some a =>
    by_cases l : i=a.tape
    · subst i; simp [Rule.fire,change]; exact Tape.area_le _ _
    simp [Rule.fire,change,l]

theorem steps_space (p : Program) (t : Nat) (x w : Word) (i : Nat) :
    ((steps p t (initial x w)).2 i).area ≤ x.length+w.length+2*t := by
  induction t with
  | zero =>
    simp [steps,initial,inputs,Tape.start,Tape.area]
    split <;> try split
    all_goals simp
  | succ t ih =>
    rw [steps,Nat.mul_succ];have := step_space p (steps p t (initial x w)) i
    omega

end TM
end Uniform
