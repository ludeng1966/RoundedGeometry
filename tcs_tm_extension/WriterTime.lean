import WriterRoot

/-! One autonomous program returns the two answers and every bit of
the DAG. A malformed word gives the failure pair and an empty graph.
Every input, including an input with a single anchor slice, is covered. -/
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

def pairTable := Duo.together (control false) (control true)
def fullTable := Duo.together pairTable (table false)
def fullChunk := Spool.delayed (table true)

theorem machine_fast : Quick fullTable :=
  Duo.together_quick (Duo.together_quick (control_quick false) (control_quick true))
    (table_quick false)

theorem chunk_fast : Quick fullChunk := Spool.delayed_quick (table_quick true)

def totalRoom (w : Word) := 5 + roomPair w + capacity w + 2*(6*w.length+19)
def visits (w : Word) := (effort w+effort w+3)+effort w+3
def answer (w : Word) := TM.wrap (both w) (stream w)
def failure := TM.wrap Engine.failure []

theorem total_small : Small List.length totalRoom :=
  (((Small.const 5).add roomPair_small).add capacity_small).add
    ((Small.const 2).mul (((Small.const 6).mul (Small.base List.length)).add (.const 19)))

theorem trace (w : Word) :
    Spool.Trace fullTable fullChunk w (totalRoom w) [] (TM.wrap (both w) []) []
      (stream w) (visits w) := by
  exact Spool.paired (both_eval w) (total w) (by have := both_length w;unfold totalRoom;omega)

theorem packed (w : Word) : TM.wrap (both w) [] ++ stream w = answer w := by
  simp [answer,TM.wrap]

theorem positive (w : Word) : 0 < work w := by
  unfold work
  split
  · exact plan_positive _
  exact Nat.zero_lt_one

theorem visits_bound (w : Word) : visits w+1 ≤ 76 * work w := by
  have := effort_bound w
  have := positive w
  unfold visits;omega

theorem timed : Timed id answer work := by
  have a := Spool.time (u:=id) (v:=fun w => TM.wrap (both w) []) (w:=stream)
    machine_fast chunk_fast total_small trace
  simp only [packed] at a
  exact normalize a 76 visits_bound

theorem pure_stream : Timed id stream work := by
  have a := Spool.time (u:=id) (v:=fun _ => []) (w:=stream)
    (table_quick false) (table_quick true) capacity_small total
  simp only [List.nil_append] at a
  exact normalize a 25 (fun w => by have := effort_bound w;omega)

theorem unpack_answer (w : Word) : unpack (answer w)=(both w,stream w) :=
  unpack_wrap ..

theorem answer_length (w : Word) :
    (answer w).length = 2*(both w).length+1+(stream w).length := by
  simp only [answer,TM.wrap,List.length_append,header_length]
  omega

theorem reject (w : Word) : answer w=failure ↔ ¬∃I,readBits3 w=some I ∧ I.Legal := by
  constructor
  · intro h
    have g := congrArg (fun v => (unpack v).1) h
    simp only [unpack_answer,failure,unpack_wrap] at g
    exact (both_reject w).mp g
  intro h
  rw [answer,(both_reject w).mpr h,rejected ((no_book w).mpr h)]
  rfl

theorem saved (s : Book) :
    circuitStream s.word=some (stream s.word) ∧
    (stream s.word).length=nodes s.word s.obj*(2*s.word.length+5) ∧
    Graph.read (s.word.length+2) (stream s.word)=circuit s.obj := by
  obtain ⟨v,g,h,p⟩ := Front.stream_ok s.decoded s.ok
  have e : stream s.word=v := by rw [stream,g];rfl
  rw [e]
  exact ⟨g,h,p⟩

end Writer
end Uniform
