import WriterBranches

/-! The same decoder and the same partition/period decisions as in
the numerical evaluator, with one streamed copy of each shared body. -/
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
open DAG
variable {u₀ v₀ v₁ v₂ : Word} {α₁ : Type} {p q₁ : Plan α₁} {c₀ : Schedule}
open Cursor
variable {c l r₁ r₂ : Cursor}
variable {parts : Nat → Nat → Plan (Letter s.obj)} {bill : Nat → Nat → Nat}

def Program (s : Book) (pre : Word) (parts : Nat → Nat → Plan (Letter s.obj))
    (bill : Nat → Nat → Nat) := Thin s pre ∧ ∀ a n, a+n≤H s.obj →
      Draw s (callOn pre a n) (parts a n) (4*bill a n)

theorem lines (s : Book) (a n : Nat) (b : a+n ≤ lengthY s.obj) :
    Draw s (callOn Engine.scan a n) ((extract s.obj).raw a n) (2*n+1) := by
  induction n generalizing a with
  | zero =>
    have h := scan_ok false s.word a 0
    rw [scanStep,ite_eq_left rfl] at h
    exact blank ((scanThin s).fits b) h
  | succ n ih =>
    have h := scan_ok false s.word a (n+1)
    rw [scanStep,ite_eq_right (Nat.succ_ne_zero n),Nat.add_sub_cancel] at h
    rw [raw_succ]
    exact (Draw.load ((scanThin s).fits b) h (ih (a+1) (by omega)) _).more (by omega)

theorem direct (s : Book) : Program s Engine.scan (extract s.obj).raw scanJobs :=
  ⟨scanThin s,fun a n b =>
    (lines s a n (Nat.le_trans b (Nat.le_max_right ..))).more (by unfold scanJobs;omega)⟩

theorem Program.grouped (p : Program s pre parts bill) (v : Few s R) :
    Draw s (group pre R) ((extract s.obj).assemble parts R) (4*assembleJobs bill R+1) := by
  induction R with
  | nil => exact blank (p.1.batch v) (group_ok false s.word pre [])
  | cons z R ih =>
    have b := v.2 z (by simp)
    have m := p.2 z.start z.seams (by unfold Rail.Inside at b;omega)
    have h : control false s.word (group pre (z::R))
        (invoke (callOn pre z.start z.seams) (afterFirst z (group pre R))) :=
      group_ok false s.word pre (z::R)
    exact (Draw.group (p.1.batch v) h m (ih v.tail)
      ((extract s.obj).seam (z.start+z.seams))).more (by rw [assembleJobs];omega)

theorem Program.grid (p : Program s pre parts bill) (v : Thin s (splitAt t₀ pre)) :
    Program s (splitAt t₀ pre) ((extract s.obj).subdivide t₀ parts)
      ((extract s.obj).splitJobs t₀ bill) := by
  refine ⟨v,fun a n b => ?_⟩
  have j := p.grouped (splitFew s t₀ a n b)
  have e := Draw.relay (v.fits (Nat.le_trans b (Nat.le_max_right ..)))
    (grid_ok false s t₀ pre a n b) j
  exact e.more (by unfold splitJobs;omega)

theorem Program.powered (p : Program s pre parts bill) {a n m : Nat}
    (u : Engine.Fits s q) (e : control false s.word q (repeatStep pre m a n))
    (b : a+n≤H s.obj) :
    Draw s q (repeatPlan (g:=extract s.obj) (Guards.steps (H s.obj)) m parts a n)
      (4*repeatJobs m bill a n) := by
  unfold repeatStep at e
  unfold repeatPlan repeatJobs
  by_cases w : 2*m≤n
  · rw [ite_eq_left w] at e
    rw [ite_eq_left w,ite_eq_left w]
    have c := Nat.div_mul_le_self n m
    have h₁ := p.2 a m (by omega)
    have z : a+n/m*m+(n-n/m*m)≤H s.obj := by omega
    have k : n/m≤H s.obj := Nat.le_trans (Nat.div_le_self ..) (by omega)
    exact (Draw.repeat u e k h₁ (p.2 _ _ z)).more (by dsimp only;omega)
  rw [ite_eq_right w] at e
  rw [ite_eq_right w,ite_eq_right w]
  exact (Draw.relay u e (p.2 _ _ b)).more (by omega)

end Writer
end Uniform
