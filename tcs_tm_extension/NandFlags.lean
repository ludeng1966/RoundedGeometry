import NandGlue

/-! Boolean operations and a four-gate hardwired parameter bit.
The parameter may depend on the input and site, never on the witness. -/
namespace Uniform
open Counting
variable {X Y Z : Type} {μ : X → Nat} {f g h : X → Nat} {m n k i j : Nat}
variable {E : Env X} {G : Env Y} {F : Env Z} {r : Y → X}
variable {u v w : X → Word} {x : X} {s : Bank}
variable {a b : X → Bool}
open Wiring.Rows
variable {A B : Type} {enc : A → Word} {src : B → Word} {r₁ r₂ : A → Nat}
open Wiring.Rows.Circuit
variable {d e l o : Nat} {R S : Nat → Nat × Nat} {ξ : Bits}
namespace Layout
variable {S : Sheet} {z : X → Site S} {c c₁ c₂ c₃ : Signal S}
variable {P Q : Site S → Gates} {s₀ : Site S → Nat}

theorem Built.not (p : Built c) : Built (fun x v => !c x v) :=
  (p.nand p).eq (by intros;simp)

theorem Built.and (p : Built c₁) (q : Built c₂) : Built (fun x v => c₁ x v && c₂ x v) :=
  (p.nand q).not.eq (by intros;simp)

theorem Built.or (p : Built c₁) (q : Built c₂) : Built (fun x v => c₁ x v || c₂ x v) :=
  (p.not.nand q.not).eq (by intro x v;cases c₁ x v <;> cases c₂ x v <;> rfl)

theorem Built.ite (p : Built c₁) (q : Built c₂) (r : Built c₃) :
    Built (fun x v => if c₁ x v then c₂ x v else c₃ x v) :=
  ((p.and q).or (p.not.and r)).eq (by intro x v;cases c₁ x v <;> simp)

def control (a : Bool) (n i : Nat) : Nat × Nat :=
  if i=0 then (0,0) else if i=1 then (0,n) else if i=2 then (n+1,n+1)
  else (n+1,if a then n+2 else n+1)

theorem control_ok (a : Bool) (n : Nat) (v : Bits) (h : 0<n) :
    run (control a n) n v 4 (n+4-1) = a := by
  have u := show run (control a n) n v 1 n = !v 0 by simp [run,control,output,put]
  have t := run_before (control a n) n v 1 h
  have w : run (control a n) n v 2 (n+1)=true := by
    rw [run]
    simp only [put,↓reduceIte,output,control,show (1:Nat)≠0 by decide,t,u]
    cases v 0 <;> rfl
  have b : run (control a n) n v 3 (n+2)=false := by
    rw [run];simp only [put,↓reduceIte,output,control,show (2:Nat)≠0 by decide,
      show (2:Nat)≠1 by decide,w];rfl
  have z := run_stable (control a n) n v (show n+1<n+2 by omega) (show 2≤3 by decide)
  rw [run,show n+4-1=n+3 by omega]
  cases a <;> simp only [put,↓reduceIte,output,control,show (3:Nat)≠0 by decide,
      show (3:Nat)≠1 by decide,show (3:Nat)≠2 by decide,z,w,b,Bool.false_eq_true] <;> rfl

theorem control_fast {bit : X → Bool} (a : Bit E bit) (n : Num E f) (j : Num E g) :
    Num E (fun x => (control (bit x) (f x) (g x)).1) ∧
    Num E (fun x => (control (bit x) (f x) (g x)).2) := by
  have b := j.zeroTest
  have c := j.same (.const 1)
  have d := j.same (.const 2)
  refine ⟨(b.choose (.const 0) (c.choose (.const 0) n.succ)).eq ?_,
    (b.choose (.const 0) (c.choose n (d.choose n.succ (a.choose n.succ.succ n.succ)))).eq ?_⟩
  all_goals intro x; simp [control];repeat' first | rfl | split

theorem Built.flag {b : Site S → Bool} (a : Flag b) :
    Built (fun x _ => b x) := by
  refine ⟨4,by decide,fun d _ l => ⟨fun x => control (b x) (base d x+l),?_,?_,?_⟩⟩
  · intro x j k
    have u := S.live x.word
    unfold control base
    repeat' first | omega | split | dsimp
  · intro X E z h
    exact ⟨fun e q _ => control_fast (a (h.lift e)) (((h.lift e).base d).add (.const l)) q⟩
  intro x v w _
  exact control_ok _ _ _ (by unfold base; have := S.live x.word;omega)

theorem Built.const (b : Bool) : Built (S:=S) (fun _ _ => b) :=
  flag (fun _ => Bit.const _)

theorem Built.unary (p : Built c) (u : Bool → Bool) :
    Built (fun x v => u (c x v)) :=
  (p.ite (.const (u true)) (.const (u false))).eq (by intro x v; cases c x v <;> rfl)

end Layout
end Uniform
