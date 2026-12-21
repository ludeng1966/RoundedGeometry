import WriterRender

/-! Executable equality test for the canonical certificate. The bound
uses the length of the candidate. A too-short candidate cannot force
a full pass over an exponentially longer canonical output. -/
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

theorem execute_more {y : Word × Word} {r : List Word}
    (h : execute d n q r z=some y) (l : n≤m) :
    execute d m q r z=some y := by
  induction n generalizing m q r z with
  | zero => rw [execute.eq_def] at h;contradiction
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      rw [execute.eq_def] at h ⊢
      dsimp only at h ⊢
      split at h <;> rename_i e <;> simp only [e,↓reduceIte] at *
      · exact ih h (by omega)
      cases r with
      | nil => exact h
      | cons f fs => exact ih h (by omega)

theorem unique {y : Word × Word} (h : execute d n [] [] []=some y) :
    y=([],stream d) := by
  have a := execute_more h (Nat.le_max_left n (fuel d))
  have b := execute_more (show execute d (fuel d) [] [] []=some ([],stream d) from render_ok d)
    (Nat.le_max_right n (fuel d))
  exact Option.some.inj (a.symm.trans b)

theorem long_enough (w : Word) :
    work w ≤ (Writer.answer w).length := by
  rw [answer_length]
  cases h : valid w with
  | false => rw [work,h];simp;omega
  | true =>
    let s : Book := ⟨w,Engine.read w,(valid_read h).1,(valid_read h).2⟩
    have p : work w=nodes w (Engine.read w) := work_ok s
    have g : (stream w).length = nodes w (Engine.read w)*(2*w.length+5) := (saved s).2.1
    have := Nat.le_mul_of_pos_right (nodes w (Engine.read w)) (by omega : 0<2*w.length+5)
    omega

def assemble (w v : Word) :=
  let I := Engine.read w
  let r := Graph.read (w.length+2) v
  let reply := fun σ => Border.output (replay I σ r)
  TM.wrap (TM.wrap (reply false) (reply true)) v

theorem assemble_ok (h : valid d=true) : assemble d (stream d)=Writer.answer d := by
  let b : Book := ⟨d,Engine.read d,(valid_read h).1,(valid_read h).2⟩
  have a : circuitStream d=some (stream d) := (saved b).1
  have p := produce_ok d
  rw [produce,graph_ok,a] at p
  exact p

def judge (w v : Word) := if valid w then
    match execute w (16*v.length+7) [] [] [] with
    | none => false
    | some (_,g) => decide (assemble w g=v)
  else false

theorem judge_ok (w v : Word) :
    judge w v = (valid w && decide (Writer.answer w=v)) := by
  cases h : valid w with
  | false => rw [judge,h];rfl
  | true =>
    rw [judge,ite_eq_left h,Bool.true_and]
    cases z : execute w (16*v.length+7) [] [] [] with
    | some p =>
      rw [unique z];dsimp only;rw [assemble_ok h]
    | none =>
      have ne : Writer.answer w≠v := by
        intro e
        have l := long_enough w
        rw [e] at l
        have k : effort w≤16*v.length+7 := by
          rw [effort,ite_eq_left h]
          rw [work,ite_eq_left h] at l
          omega
        obtain ⟨j,_,a⟩ := run (total w) [] _ k
        have b : execute w (16*v.length+7) [] [] []=some ([],stream w) := a
        rw [b] at z
        contradiction
      simp [ne]

end Interpreter
end Writer
end Uniform
