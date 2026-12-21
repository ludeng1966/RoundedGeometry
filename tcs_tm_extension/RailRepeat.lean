import RailAssemble

/-! A long interval induces just two child calls. Repeated periods
are handled inside the polynomial-time powering transition. -/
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

theorem Program.powered (p : Program s σ pre parts bill) {a n m : Nat}
    (u : Fits s q₀) (e : control σ s.word q₀ (repeatStep pre m a n))
    (b : a+n≤H s.obj) :
    Emit s σ q₀ (repeatPlan (g:=extract s.obj) (Guards.steps (H s.obj)) m parts a n)
      (4*repeatJobs m bill a n) := by
  unfold repeatStep at e
  unfold repeatPlan repeatJobs
  by_cases w : 2*m≤n
  · rw [ite_eq_left w] at e
    rw [ite_eq_left w,ite_eq_left w]
    have c := Nat.div_mul_le_self n m
    have h₁ := p.2 a m (by omega)
    have z : a+n/m*m+(n-n/m*m)≤H s.obj := by omega
    have h₂ := p.2 _ _ z
    have l := compact s σ (parts a m)
    have v : n/m≤lengthY s.obj := by have := Nat.div_le_self n m;unfold lengthY;omega
    have j := join_plain s σ (.share (parts a m) (DAG.binary (Guards.steps (H s.obj)) (n/m)))
      (parts (a+n/m*m) (n-n/m*m))
    have y := Eval.call (power_width p.1 v (Nat.le_trans z (Nat.le_max_right ..)) l)
      (power_ok σ s (n/m) _ _ l) h₂ j
    exact (Eval.call u e h₁ y).more (by dsimp only;omega)
  rw [ite_eq_right w] at e
  rw [ite_eq_right w,ite_eq_right w]
  exact (Emit.relay u e (p.2 _ _ b)).longer (by omega)

theorem recurse_run (s : Book) (σ : Bool) (e d : Nat) (S : List Nat)
    (v : Admissible s e d S) :
    Program s σ (recur e d S) ((extract s.obj).recurse (Guards.steps (H s.obj)) e d S)
      ((extract s.obj).jobs e d S) := by
  induction d generalizing S with
  | zero =>
    refine ⟨v.thin,fun a n b => ?_⟩
    have q := dive_ok σ s.word e 0 S v.2.2.1 a n
    rw [dive,ite_eq_left rfl] at q
    rw [recurse,jobs]
    exact (direct s σ).powered (v.thin.fits (Nat.le_trans b (Nat.le_max_right ..))) q b
  | succ d ih =>
    refine ⟨v.thin,fun a n b => ?_⟩
    have q := dive_ok σ s.word e (d+1) S v.2.2.1 a n
    rw [dive,ite_eq_right (Nat.succ_ne_zero d),Nat.add_sub_cancel] at q
    have m := v.thin.fits (Nat.le_trans b (Nat.le_max_right ..))
    rw [recurse,jobs]
    dsimp only [nextPre] at q ⊢
    by_cases l : coarsest e S ≤ e+1
    · simp only [ite_eq_left l] at q ⊢
      exact (direct s σ).powered m q b
    simp only [ite_eq_right l] at q ⊢
    have w := v.next (coarsest e S)
    have c := w.grid (t₀:=coarsest e S-1) (by have := v.top;omega)
    exact ((ih _ w).grid c).powered m q b

theorem segments (s : Book) (σ : Bool) :
    let g := extract s.obj
    Program s σ segment (g.segment (Guards.steps (H s.obj)) (Cost.depth s.obj))
      (g.segmentJobs (Cost.depth s.obj)) := by
  refine ⟨segmentThin s,fun a n b => ?_⟩
  have p := recurse_run s σ _ _ _ (starting s b)
  have z := Emit.relay ((segmentThin s).fits (Nat.le_trans b (Nat.le_max_right ..)))
    (segment_ok σ s a n b) (p.2 _ _ b)
  exact z.longer (by unfold segmentJobs;omega)

end Engine
end Rail
end Uniform
