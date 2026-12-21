import WriterTime

/-! Total transducers for the restricted domains. Refusing an input
before starting the recursive walk also suppresses the stream. -/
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
variable {test : Word → Bool} {P Q : Return.Rule} {t : Nat → Nat}

theorem guarded {b : Nat} {bad : Word}
    (p : Spool.Trace P Q w₀ b q y z₁ z₂ n) (h : test w₀=true) :
    Spool.Trace (Return.guarded test bad P) (Return.guarded test [] Q)
      w₀ b q y z₁ z₂ n := by
  induction p with
  | leaf a r v =>
    exact .leaf a (by rw [Return.guarded,ite_eq_left h];exact r)
      (by rw [Return.guarded,ite_eq_left h];exact v)
  | call a r v _ _ i j =>
    exact .call a (by rw [Return.guarded,ite_eq_left h];exact r)
      (by rw [Return.guarded,ite_eq_left h];exact v) i j
  | more _ l ih => exact ih.more l

def restricted (test : Word → Bool) (w : Word) :=
  if test w then answer w else failure

theorem gated (fast : Fast id (fun w => [test w])) {bound : Word → Nat}
    (a : Small List.length bound) (l : ∀ w, test w=true → work w ≤ bound w) :
    PolynomialTime id (restricted test) := by
  let val := fun w => if test w then TM.wrap (both w) [] else failure
  let tape := fun w => if test w then stream w else []
  let count := fun w => if test w then visits w else 1
  have e (w) : Spool.Trace (Return.guarded test failure fullTable)
      (Return.guarded test [] fullChunk) w (totalRoom w) [] (val w) [] (tape w) (count w) := by
    cases h : test w with
    | false =>
      simp only [val,tape,count,h,Bool.false_eq_true,↓reduceIte]
      exact .leaf (z:=[]) (Nat.zero_le _) (by rw [Return.guarded,h];rfl)
        (by rw [Return.guarded,h];rfl)
    | true =>
      simp only [val,tape,count,h,ite_true]
      exact guarded (trace w) h
  have p := Spool.time (u:=id) (v:=val) (w:=tape)
    (Quick.guarded machine_fast fast failure) (Quick.guarded chunk_fast fast []) total_small e
  have d : (fun w => val w++tape w)=restricted test := by
    funext w
    cases h : test w <;> simp [val,tape,restricted,h,packed]
  rw [d] at p
  apply p.polynomial
  apply (((Small.const 76).mul a).add (.const 2)).le
  intro w
  change count w+1≤76*bound w+2
  unfold count
  split
  · have := l w (by assumption)
    have := visits_bound w
    omega
  omega

theorem thresholds {d : Word → Nat} (q : Fast id (fun w => unary (d w)))
    (r : Small List.length (fun w => 70 ^ d w)) :
    PolynomialTime id (restricted (fun w => meets (d w) w)) := by
  apply gated (thresholds_fast (d:=d) q) (charge_small (Small.base List.length) d r)
  intro w v
  obtain ⟨I,a,b,c⟩ := (meets_iff (d w) w).mp v
  let s : Book := ⟨w,I,a,b⟩
  change work s.word ≤ Cost.fixedMax s.word.length (d s.word)
  rw [work_ok,nodes_eq s.decoded s.ok]
  exact Cost.fixed_depth s.decoded s.ok c

theorem fixed (d : Nat) : PolynomialTime id (restricted (meets d)) :=
  thresholds (d:=fun _ => d) (by intro X E v _;exact .const _) (.const (70^d))

theorem logarithmic (k d : Nat) :
    PolynomialTime id (restricted (fun w => meets (ceiling k d w.length) w)) := by
  apply thresholds (d:=fun w => ceiling k d w.length)
  · intro X E u b
    change Calc E u at b
    exact ((Num.const k).mul b.length.succ.binary.log).add (.const d)
  exact ((((Small.base List.length).add (.const 1)).pow (7*k)).mul (.const (70^d))).le
    (fun w => log_bound k d w.length)

theorem affordable (p : Poly t) : PolynomialTime id (restricted (enough t)) := by
  have a : Small List.length (fun w : Word => t w.length) := ⟨t,p,fun _ => Nat.le_refl _⟩
  apply gated (test:=enough t) (enough_fast p) ((Small.const 571).mul a)
  intro w h
  obtain ⟨v,b⟩ := Bool.and_eq_true_iff.mp h
  rw [work,ite_eq_left v]
  exact Nat.le_trans (Cost.plan_volume _) (Nat.mul_le_mul_left _ (of_decide_eq_true b))

theorem restricted_reject (d : Nat) (w : Word) :
    restricted (meets d) w=failure ↔ ¬∃I,readBits3 w=some I ∧ I.Legal ∧ Cost.depth I ≤ d := by
  rw [← meets_iff,restricted]
  split
  · rename_i h
    obtain ⟨I,a,b,_⟩ := (meets_iff d w).mp h
    exact iff_of_false (fun r => (reject w).mp r ⟨I,a,b⟩) (fun r => r h)
  simp [*]

end Writer
end Uniform
