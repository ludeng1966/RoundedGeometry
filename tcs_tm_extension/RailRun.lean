import RailWidth

/-! Evaluation certificates for the direct sweep and binary merges.
The semantic value is the original plan run with the real leaves. -/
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

def value (s : Book) (σ : Bool) (p : Plan (Letter s.obj)) : Cell s :=
  p.run none (fun t => some (leaf s.ok σ t)) (link s)

def Emit (s : Book) (σ : Bool) (q : Word) (p : Plan (Letter s.obj)) (n : Nat) :=
  Eval (control σ) s.word (capacity s.word) q (data s (value s σ p)) n

theorem compact (s : Book) (σ : Bool) (p : Plan (Letter s.obj)) : Border.Short (value s σ p) := by
  induction p with
  | empty => exact Border.short_none _
  | seam t => exact Border.short_base (n:=nRows s.obj) (Front.test s.ok σ t)
  | join _ _ l r => exact Border.short_join l r
  | share _ c h => exact Border.short_power h c

theorem Emit.longer (h : Emit s σ q₀ P₀ n) (b : n≤m) : Emit s σ q₀ P₀ m :=
  Eval.more h b

theorem Emit.relay {q : Word} (a : Fits s q₀) (v : control σ s.word q₀ (invoke q echo))
    (h : Emit s σ q P₀ n) : Emit s σ q₀ P₀ (n+1+1) :=
  Eval.call a v h (.leaf (echo_width (compact s σ P₀)) (echo_ok σ s.word _))

theorem raw_succ (g : Input) (a n : Nat) :
    g.raw a (n+1)=.join (.seam (g.seam a)) (g.raw (a+1) n) := by
  have e := g.break_word a (i:=0) (n:=n+1) (Nat.succ_pos _)
  have h : g.word a (n+1)=g.seam a :: g.word (a+1) n := by
    simpa [show g.word a 0=[] by simp [word]] using e.symm
  rw [raw,h,Plan.direct];rfl

theorem sweep (s : Book) (σ : Bool) (a n : Nat) (b : a+n ≤ lengthY s.obj) :
    Emit s σ (callOn scan a n) ((extract s.obj).raw a n) (2*n+1) := by
  induction n generalizing a with
  | zero =>
    have h := scan_ok σ s.word a 0
    rw [scanStep,ite_eq_left rfl] at h
    exact Eval.leaf ((scanThin s).fits b) h
  | succ n ih =>
    have h := scan_ok σ s.word a (n+1)
    rw [scanStep,ite_eq_right (Nat.succ_ne_zero n),Nat.add_sub_cancel] at h
    have r := ih (a+1) (by omega)
    have l := compact s σ ((extract s.obj).raw (a+1) n)
    have z : a<lengthY s.obj := by omega
    have t := Eval.leaf (join_width (s:=s) z true (Border.short_none _) l)
      (merge_ok σ s a z true none _)
    rw [raw_succ]
    exact (Eval.call ((scanThin s).fits b) h r t).more (by omega)

theorem sweep_part (s : Book) (σ : Bool) (a n : Nat) (b : a+n≤H s.obj) :
    Emit s σ (callOn scan a n) ((extract s.obj).raw a n) (4*scanJobs a n) :=
  (sweep s σ a n (Nat.le_trans b (Nat.le_max_right ..))).longer (by unfold scanJobs;omega)

theorem positive (s : Book) : 0 < lengthY s.obj := by unfold lengthY;omega

theorem join_plain (s : Book) (σ : Bool) (p q : Plan (Letter s.obj)) :
    Emit s σ (merge 0 false (data s (value s σ p)) ++ data s (value s σ q)) (.join p q) 1 :=
  Eval.leaf (join_width (positive s) false (compact s σ p) (compact s σ q))
    (merge_ok σ s 0 (positive s) false _ _)

end Engine
end Rail
end Uniform
