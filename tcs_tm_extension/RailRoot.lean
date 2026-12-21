import RailRepeat

/-! End-to-end run from the empty command to the exact count and
reachability bit, for both branches and the one-slice special case. -/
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
variable {B : X → Book} {K : Book} {p q : (x : X) → Cell (B x)}
variable {s : Book} {α β : Cell s} {a₀ e₀ d₀ t₀ : Nat} {A : List Nat}
variable {R : List Run} {pre : Word}
open DAG
variable {q₀ : Word} {P₀ P₁ : Plan (Letter s.obj)}
variable {parts : Nat → Nat → Plan (Letter s.obj)} {bill : Nat → Nat → Nat}

theorem rootFew (s : Book) : Few s ((extract s.obj).runs (H s.obj)) :=
  ⟨Nat.le_trans (Cost.span_bound s.decoded s.ok) (Nat.le_add_right ..),runs_fit _⟩

theorem root_eval (s : Book) (σ : Bool) :
    Emit s σ (rootJob s.obj) (plan s.obj) (16*(plan s.obj).cost+5) := by
  by_cases h : H s.obj=0
  · rw [rootJob,ite_eq_left h,plan,ite_eq_left h,Plan.cost]
    have y : 0+1≤lengthY s.obj := positive s
    exact (sweep s σ 0 1 y).longer (by decide)
  rw [rootJob,ite_eq_right h,plan,ite_eq_right h]
  let g := extract s.obj
  let n := H s.obj
  have m := g.compiler_fit n
  have p : Emit s σ (if 2*n≤Cost.goalCost s.obj then callOn scan 0 n else group segment (g.runs n))
      (g.build n) (4*g.compilerJobs n+1) := by
    have a : 0+n≤H s.obj := by unfold n;omega
    by_cases w : 2*n ≤ Cost.goalCost s.obj
    · rw [ite_eq_left w,build,compilerJobs]
      dsimp only
      erw [ite_eq_left w,ite_eq_left w]
      exact ((direct s σ).2 0 n a).longer (Nat.le_add_right ..)
    rw [ite_eq_right w,build,compilerJobs]
    dsimp only
    erw [ite_eq_right w,ite_eq_right w]
    exact (segments s σ).grouped (rootFew s)
  exact p.longer (by change 4*g.compilerJobs n+1≤16*(g.build n).cost+5;omega)

theorem root_result (s : Book) (σ : Bool) :
    Border.readResult (value s σ (plan s.obj))=solve s.ok σ := rfl

theorem input_eval (s : Book) (σ : Bool) :
    Eval (control σ) s.word (capacity s.word) [] (Border.output (solve s.ok σ))
      (16*(plan s.obj).cost+7) := by
  have a := start_ok σ s.word
  obtain ⟨v,g⟩ := accepts_book s
  rw [boot,ite_eq_left v,g] at a
  have b : (Border.readResult (value s σ (plan s.obj))).1 < 2^bits s.word :=
    Cost.output_bits s.decoded s.ok σ
  have z := Eval.leaf (finish_width (compact s σ (plan s.obj))) (finish_ok σ s _ b)
  exact (Eval.call (Nat.zero_le _) a (root_eval s σ) z).more (by omega)

def reply (σ : Bool) (w : Word) := match solveBits σ w with
  | none => [false]
  | some out => Border.output out

def effort (w : Word) :=
  if valid w then 16*(plan (read w)).cost+7 else 1

theorem reply_ok (s : Book) (σ : Bool) :
    reply σ s.word=Border.output (solve s.ok σ) := by
  simp [reply,solveBits,s.decoded,(Classify.legal_iff _).mpr s.ok]

theorem rejected {w : Word} (h : valid w=false) : ¬∃I,readBits3 w=some I ∧ I.Legal := by
  rintro ⟨I,a,b⟩
  exact Bool.false_ne_true (h.symm.trans (accepts_book ⟨w,I,a,b⟩).1)

theorem effort_ok (s : Book) : effort s.word=16*(plan s.obj).cost+7 := by
  obtain ⟨h,t⟩ := accepts_book s
  rw [effort,ite_eq_left h,t]

theorem total_eval (σ : Bool) (w : Word) :
    Eval (control σ) w (capacity w) [] (reply σ w) (effort w) := by
  cases h : valid w with
  | false =>
    have p := start_ok σ w
    rw [boot,h] at p
    rw [effort,h,reply,(no_answer w σ).mpr (rejected h)]
    exact Eval.leaf (Nat.zero_le _) p
  | true =>
    let s : Book := ⟨w,read w,(valid_read h).1,(valid_read h).2⟩
    change Eval _ s.word _ [] (reply σ s.word) (effort s.word)
    rw [reply_ok,effort_ok]
    exact input_eval s σ

theorem time (σ : Bool) : Timed id (reply σ) (fun x => effort x+1) :=
  Quick.timed (R:=control σ) (u:=id) (control_quick σ) capacity_small (total_eval σ)

end Engine
end Rail
end Uniform
