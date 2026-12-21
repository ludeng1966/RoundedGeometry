import PhaseWriter

/-! An executable reader for the small commands. The interpretation
will be shown to agree with every reachable local action. -/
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

abbrev Fn := Word → Word → Action

def Matches (project : Word → Action → Action) (S : Return.Rule) (f : Fn) :=
  ∀ w q a, S w q a → f w q=project w a

def readPair (u v : Fn) (w q : Word) := if q.headD false then v w q.tail else u w q.tail
def readStart (u v : Fn) (w q : Word) := if q.isEmpty then u w q else v w q

theorem Matches.pair (l : Matches project S₁ F₁) (r : Matches project S₂ F₂) :
    Matches project (Return.pair S₁ S₂) (readPair F₁ F₂) := by
  intro w q a h
  unfold Return.pair at h
  unfold readPair
  split
  · exact r _ _ _ (by rwa [ite_eq_left (by assumption)] at h)
  exact l _ _ _ (by rwa [ite_eq_right (by assumption)] at h)

theorem Matches.start (l : Matches project S₁ F₁) (r : Matches project S₂ F₂) :
    Matches project (Return.start S₁ S₂) (readStart F₁ F₂) := by
  intro w q a h
  unfold Return.start at h
  unfold readStart
  split
  · exact l _ _ _ (by rwa [ite_eq_left (by assumption)] at h)
  exact r _ _ _ (by rwa [ite_eq_right (by assumption)] at h)

theorem matches_family (h : ∀ x, F₁ (src x) (command x)=project (src x) (act x)) :
    Matches project (family src command act) F₁ := by
  rintro w q a ⟨x,rfl,rfl,rfl⟩
  exact h x

def list : List Fn → Fn
  | [] => fun _ _ => done []
  | p::ps => readPair p (list ps)

theorem last (project : Word → Action → Action) : Matches project impossible (list []) :=
  fun _ _ _ h => False.elim h

def numbers (q : Word) := (val (unpack q).1,val (unpack q).2)

theorem numbers_ok (a b : Nat) : numbers (coord a b)=(a,b) := by
  simp [numbers,coord,unpack_wrap]

def reply (q : Word) : Reply :=
  let u := unpack q
  let r := numbers u.2
  ⟨val u.1,r.1,r.2⟩

theorem reply_ok (x : Reply) : reply (out x)=x := by
  simp [out,summary,reply,unpack_wrap,numbers_ok]

def levels : Nat → Word → List Nat
  | 0,_ => []
  | n+1,w => if w.isEmpty then [] else
      let z := unpack w
      z.1.length::levels n z.2

theorem levels_ok (L : List Nat) (a : L.length≤n) : levels n (block unary L)=L := by
  induction L generalizing n with
  | nil => cases n <;> rfl
  | cons t l ih =>
    cases n with
    | zero => simp at a
    | succ n =>
      have b : l.length≤n := by simpa using a
      rw [levels,Block.empty,Block.cons,unpack_wrap]
      simp [ih b]

def scan (w q : Word) := scanStep w (numbers q).1 (numbers q).2

def groupPart (w q : Word) :=
  let r := unpack q
  if r.2.isEmpty then done (Engine.empty w)
  else
    let t := unpack r.2
    let pair := numbers t.1.tail
    let z := Run.mk pair.1 pair.2 (t.1.headD false)
    invoke (callOn r.1 pair.1 pair.2)
      (afterFirst z (labelKey 3 ++ TM.wrap r.1 t.2))

theorem group_part (w p : Word) (l : List Run) :
    groupPart w (TM.wrap p (block runWord l))=batchStep w p l := by
  cases l with
  | nil => rw [groupPart,unpack_wrap];rfl
  | cons z l =>
    unfold groupPart
    rw [unpack_wrap]
    dsimp only
    rw [Block.empty,Block.cons,unpack_wrap]
    simp [batchStep,firstRun,runWord,numbers,unpack_wrap,group]

def descend (_w q : Word) :=
  let a := unpack q
  let b := unpack a.2
  let c := unpack b.2
  let z := numbers c.2
  dive a.1.length b.1.length (levels c.1.length c.1) z.1 z.2

def enterPart (w q : Word) := enter (Engine.read w) (numbers q).1 (numbers q).2

def grid (w q : Word) :=
  let a := unpack q
  let b := unpack a.2
  let z := numbers b.2
  sectionStep (Engine.read w) a.1.length b.1 z.1 z.2

end Interpreter
end Writer
end Uniform
