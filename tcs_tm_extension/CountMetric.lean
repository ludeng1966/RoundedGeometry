import ChainSource

/-! One metric query. The writer is clocked only by input length.
The answer is bound once. Its length on actual queries is polynomially
bounded. The postprocessor is a second deterministic machine, for
every reply, with an input-plus-reply clock. -/
namespace Uniform
open Counting
variable {X Y Z : Type} {μ : X → Nat} {f g h : X → Nat} {m n k i j : Nat}
variable {E : Env X} {G : Env Y} {F : Env Z} {r : Y → X}
variable {u v w : X → Word} {x : X} {s : Bank}
variable {a b : X → Bool}
open Wiring.Rows
variable {A B : Type} {enc : A → Word} {src : B → Word} {r₁ r₂ : A → Nat}
variable {t t₁ t₂ : A → Word → Bool}

def pairedEnv (enc : A → Word) : Env (A × Word) :=
  ⟨fun y => (enc y.1).length+y.2.length,2,fun y => inputs (enc y.1) y.2⟩

def Answers (enc : A → Word) (post : A → Nat → Nat) :=
  ∃ (p : Machine) (t : Nat → Nat), Poly t ∧ ∀ x w,
    readOut p (t ((enc x).length+w.length)) (enc x) w = binary (post x (val w))

def After (enc : A → Word) (post : A → Nat → Nat) :=
  ∀ {Y : Type} {G : Env Y} {x : Y → A} {z : Y → Nat},
    Calc G (fun y => enc (x y)) → Binary G z → Binary G (fun y => post (x y) (z y))

theorem After.machine {post : A → Nat → Nat} (h : After enc post) : Answers enc post := by
  let E := pairedEnv enc
  have a : Calc E (fun y => enc y.1) := Calc.input (i:=0) (by simp [E,pairedEnv])
    ((Small.base _).le (by intro x;exact Nat.le_add_right ..)) (by intro x;rfl)
  have b : Calc E Prod.snd := Calc.input (i:=1) (by simp [E,pairedEnv])
    ((Small.base _).le (by intro x;exact Nat.le_add_left ..)) (by intro x;rfl)
  obtain ⟨c,p,u,g⟩ := (h (x:=Prod.fst) a b.val).write 2 (Nat.le_refl _)
  refine ⟨c.machine,p,u,fun x w => ?_⟩
  have t : Ready E 2 (x,w) (inputs (enc x) w) := by
    refine ⟨fun _ _ => rfl,fun i l => ?_⟩
    simp [inputs,show i≠0 by omega,show i≠1 by omega]
  have z := (g (x,w) _ t).compile
  change steps c.machine (p ((enc x).length+w.length)) _ = _ at z
  rw [readOut,z]
  rfl

def once (write post : Machine) (q t : Nat → Nat) (oracle : Word → Word) (x : Word) :=
  let request := readOut write (q x.length) x []
  let reply := oracle request
  readOut post (t (x.length+reply.length)) x reply

def Metric (enc : A → Word) (src : B → Word) (counter : B → Nat) (f : A → Nat) :=
  ∃ (g : A → B) (d : A → Nat → Nat),
    Computes enc (fun x => src (g x)) ∧ Answers enc d ∧
    Small (fun x => (enc x).length) (fun x => (binary (counter (g x))).length) ∧
    ∀ x, d x (counter (g x)) = f x

theorem Metric.program {counter : B → Nat} (p : Metric enc src counter r₁) :
    ∃ (write post : Machine) (q t : Nat → Nat), Poly q ∧ Poly t ∧
      ∀ oracle : Word → Word, (∀ b, oracle (src b)=binary (counter b)) →
      ∀ x, once write post q t oracle (enc x) = binary (r₁ x) := by
  obtain ⟨g,d,⟨w,q,p,h⟩,⟨m,t,b,z⟩,_,v⟩ := p
  refine ⟨w,m,q,t,p,b,fun oracle e x => ?_⟩
  simp only [once,h,e,z,binary_ok,v]

def Reduction (enc : A → Word) (src : B → Word) (counter : B → Nat) (f : A → Nat) :=
  ∃ (g : A → B) (d : A → Nat → Nat),
    Fast enc (fun x => src (g x)) ∧ After enc d ∧
    Small (fun x => (enc x).length) (fun x => (binary (counter (g x))).length) ∧
    ∀ x, d x (counter (g x)) = f x

theorem Reduction.metric {counter : B → Nat} (p : Reduction enc src counter r₁) :
    Metric enc src counter r₁ := by
  obtain ⟨g,d,h,b,l,e⟩ := p
  exact ⟨g,d,Fast.machine h,After.machine b,l,e⟩

theorem Reduction.pre {C : Type} {code : C → Word} {counter : B → Nat} {g : C → A}
    (h : Reduction enc src counter r₁) (r : Fast code (fun x => enc (g x))) :
    Reduction code src counter (fun x => r₁ (g x)) := by
  obtain ⟨a,d,p,b,l,e⟩ := h
  refine ⟨fun x => a (g x),fun x => d (g x),Fast.comp (g:=g) @p @r,?_,
    l.pull (Fast.small r),fun x => e (g x)⟩
  intro Y G x z f q
  exact b (x:=fun y => g (x y)) (r (x:=x) f) q

end Uniform
