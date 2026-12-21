import WriterActions

/-! One table for the logical actions, another for the output chunks.
Both are deterministic polynomial-time local computations from the
same word and short command. -/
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

def repeated (σ : Bool) (k l j m : Nat) (t : Word) (r : Reply) :=
  let c := DAG.binary l m
  select σ (invoke (job (r.i+DAG.rounds c) (j+m*(r.j-j)) t)
    (singleJoin (tip r.i (DAG.rounds c)))) (pushes k r.i r.a c)

def repeating (σ : Bool) := family (V:=Book × Nat × Nat × Word × Reply)
  (fun x => x.1.word)
  (fun x => TM.wrap (coord x.2.1 x.2.2.1) (TM.wrap x.2.2.2.1 (out x.2.2.2.2)))
  (fun x => repeated σ (x.1.word.length+2) (Guards.steps (H x.1.obj))
    x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)

theorem repeated_quick (σ : Bool) : Quick (repeating σ) := by
  apply family_quick
  intro X E x w p
  obtain ⟨c,z⟩ := TM.split_wrap (u:=fun y => coord (x y).2.1 (x y).2.2.1)
    (v:=fun y => TM.wrap (x y).2.2.2.1 (out (x y).2.2.2.2)) p
  obtain ⟨j,m⟩ := (coordinates (f:=fun y => (x y).2.1) (g:=fun y => (x y).2.2.1)).mp c
  obtain ⟨t,v⟩ := TM.split_wrap (u:=fun y => (x y).2.2.2.1) (v:=fun y => out (x y).2.2.2.2) z
  have s := seen v
  have b := reading (B:=fun y => (x y).1) w
  obtain ⟨r,q⟩ := schedule_fast (w.length.add (.const 2)) s.cards s.ref b.height.log.succ m
  exact choose (.invoke (job_fast (s.cards.add r.binary) (j.add (m.mul (s.pos.sub j))) t)
    (single_fast (tip_fast s.cards r.binary))) q σ

def keepRule (σ : Bool) := family (V:=Word × Word) Prod.fst Prod.snd
  (fun p => select σ (done p.2) [])
def discardRule := family (V:=Word × Word) Prod.fst Prod.snd (fun _ => done [])

theorem keep_quick (σ : Bool) : Quick (keepRule σ) := by
  apply family_quick;intro X E x _ q;exact choose (.done q) (.nil _) σ

theorem discard_quick : Quick discardRule := by
  apply family_quick;intro X E x _ _;exact .done (.nil _)

def launch (σ : Bool) (w : Word) :=
  if valid w then
    if H (Engine.read w)=0 then
      select σ (done []) (Graph.encode (w.length+2) (.load 0))
    else select σ (invoke (job 0 0 (rootJob (Engine.read w))) discard) []
  else select σ (done []) []

def entry (σ : Bool) := family (V:=Word) id (fun _ => []) (launch σ)

theorem entry_quick (σ : Bool) : Quick (entry σ) := by
  apply family_quick
  intro X E u a _
  have v : Bit E (fun x => valid (u x)) :=
    (Reader.accepts_fast a).and (Reader.payload_fast a).legal
  apply Written.branch v
  · let e := E.restrict (fun x => valid (u x)=true)
    have b (x : {x // valid (u x)=true}) := valid_read x.property
    have p := of_word (a.lift e) (fun x => (b x).1) (fun x => (b x).2)
    have t := root_fast p (a.lift e) (fun x => (b x).1)
    have yes := choose (.done (Calc.nil _)) (load ((a.lift e).length.add (.const 2)) (.const 0)) σ
    have no := choose (.invoke (job_fast (.const 0) (.const 0) t) (.const discard)) (.nil _) σ
    apply (Written.choose (p.height.same (.const 0)) yes no).eq
    intro x
    simp only [launch,ite_eq_left x.property,decide_eq_true_eq,id]
  apply (choose (.done (Calc.nil _)) (.nil _) σ).eq
  intro x
  rw [launch,x.property];rfl

def table (σ : Bool) := start (entry σ) (Return.table [beginAt σ,keepRule σ,
  joining σ,marking σ,bridging σ,repeating σ,discardRule])

theorem table_quick (σ : Bool) : Quick (table σ) := by
  apply Quick.start (entry_quick σ)
  exact Quick.pair (begin_quick σ) (Quick.pair (keep_quick σ) (Quick.pair (plain_quick σ)
    (Quick.pair (marked_quick σ) (Quick.pair (bridge_quick σ)
      (Quick.pair (repeated_quick σ) (Quick.pair discard_quick impossible_quick))))))

end Writer
end Uniform
