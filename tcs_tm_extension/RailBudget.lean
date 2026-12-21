import RailRoot
import ReturnPair
import Theorem32Full

/-! One self-halting transducer for both tracks. The allowance scales
with the actual cost of the selected plan, with the malformed case
charged just one unit. -/
namespace Uniform
open Counting
variable {X Y Z : Type} {μ : X → Nat} {f g h : X → Nat} {m n k i j : Nat}
variable {E : Env X} {G : Env Y} {F : Env Z} {r : Y → X}
variable {u v w : X → Word} {x : X} {s : Bank}
variable {a b : X → Bool}
open Unified.Rails.Endpoint RN Wiring.Phase Wiring.Phase.Guards Wiring.Phase.Guards.Front
namespace Rail
variable {I : X → Instance} {J : Instance} {σ : Bool} {φ : X → Rank.Format}
variable {ax ay : Fin 3} {z t : X → Int} {d : X → Rat} {U : X → Unified.Gate 3}
variable {L : X → Rule} {r₁ r₂ : (x : X) → Row (I x)}
open Input
variable {S T : X → List Nat} {U₁ U₂ : X → List Run} {l : X → Run}
variable {label : X → Nat → Nat} {k₁ k₂ : X → Nat} {τ : X → Run × List Run}
open Return
namespace Engine
open DAG
variable {s : Book} {w₀ : Word} {out : Output}

theorem zero_span {A : Type} {P : Plan A} (h : P.cost=0) : P.trace.length=0 := by
  induction P with
  | empty => rfl
  | seam _ | join _ _ _ _ => simp [Plan.cost] at h
  | share t b ih =>
    rw [Plan.cost] at h
    rw [Plan.trace,Slices.expansion,Slices.copy_size,ih (by omega),Nat.mul_zero]

theorem plan_positive (J : Instance) : 0 < (plan J).cost := by
  apply Nat.pos_of_ne_zero
  intro h
  have b := zero_span h
  rw [(plan_spec J).1,Input.word_length,lengthY] at b
  omega

def work (w : Word) := if valid w then (plan (read w)).cost else 1
def both (w : Word) := TM.wrap (reply false w) (reply true w)
def roomPair (w : Word) :=
  5 + capacity w + capacity w + 2*(2*w.length+6) + (2*w.length+6)

theorem work_ok (s : Book) : work s.word=nodes s.word s.obj := by
  obtain ⟨a,b⟩ := accepts_book s
  rw [work,ite_eq_left a,b,nodes_eq s.decoded s.ok]

theorem effort_bound (w : Word) : effort w + 2 ≤ 25 * work w := by
  unfold effort work
  have a := plan_positive (read w)
  split <;> omega

theorem reply_length (σ : Bool) (w : Word) : (reply σ w).length ≤ 2*w.length+6 := by
  cases h : valid w with
  | false =>
    rw [reply,(no_answer w σ).mpr (rejected h)]
    simp
  | true =>
    let s : Book := ⟨w,read w,(valid_read h).1,(valid_read h).2⟩
    have b := binary_bound (Cost.output_bits s.decoded s.ok σ)
    change (reply σ s.word).length ≤ 2*s.word.length+6
    rw [reply_ok,Border.output,List.length_cons,List.length_cons]
    omega

theorem roomPair_small : Small List.length roomPair := by
  have b := ((Small.const 2).mul (Small.base (fun w : Word => w.length))).add (.const 6)
  exact ((((Small.const 5).add capacity_small).add capacity_small).add
    ((Small.const 2).mul b)).add b

theorem both_eval (w : Word) :
    Eval (Duo.together (control false) (control true)) w (roomPair w) [] (both w)
      (effort w + effort w + 3) := by
  exact Duo.paired (total_eval false w) (total_eval true w) (by
    have := reply_length false w
    have := reply_length true w
    unfold roomPair
    omega)

theorem both_time : Timed id both (fun w => effort w + effort w + 3 + 1) :=
  Quick.timed (R:=Duo.together (control false) (control true)) (u:=id)
    (Duo.together_quick (control_quick false) (control_quick true)) roomPair_small
    (f:=fun w => effort w + effort w + 3) both_eval

theorem normalize {L : Type} {i o : L → Word} {g r : L → Nat} (h : Timed i o g) (k : Nat)
    (l : ∀ x, g x ≤ k * r x) : Timed i o r := by
  obtain ⟨p,t,a,b⟩ := h
  refine ⟨p,_,(Poly.const k).mul a,fun x => (b x).later ?_⟩
  rw [← Nat.mul_assoc,Nat.mul_comm (r x)]
  exact Nat.mul_le_mul_right _ (l x)

theorem time_nodes (σ : Bool) : Timed id (reply σ) work :=
  normalize (time σ) 25 (fun w => by have := effort_bound w;omega)

theorem both_nodes : Timed id both work :=
  normalize both_time 50 (fun w => by have := effort_bound w;omega)

end Engine
end Rail
end Uniform
