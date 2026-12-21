import SingleCall
import ReturnGate

/-! A clock is not needed as an auxiliary machine input. Recompile
the clocked outputs into finite programs which reach a halting state
within polynomial time and thereafter stay at the answer. -/
namespace Uniform
open Counting Wiring.Rows
variable {X Y : Type} {E : Env X} {u v : X → Word} {j : X → Nat}
variable {A B C : Type} {enc : A → Word} {src : B → Word} {target : C → Word}
variable {a : A → Nat} {b : B → Nat} {c : C → Nat} {post : A → Nat → Nat}
variable {f g : Word → Nat} {q t : Nat → Nat}
variable {μ : X → Nat} {w : X → Word}
namespace TM
variable {p : Program} {y z x : Word}

def Stopped (p : Program) (n : Nat) (x w : Word) :=
  p.length≤(steps p n (initial x w)).1

theorem run_pair {u v w : X → Word} {μ : X → Nat}
    (h : Calc ⟨μ,2,fun x => inputs (u x) (v x)⟩ w) :
    ∃ (p : Program) (t : Nat → Nat), Poly t ∧ ∀ x,
      Stopped p (t (μ x)) (u x) (v x) ∧ answer p (t (μ x)) (u x) (v x)=w x := by
  obtain ⟨c,t,d,e⟩ := h 2 (Nat.le_refl _)
  refine ⟨compile c.machine,_,(Poly.const 2).mul d,fun x => ?_⟩
  have ready : Ready ⟨μ,2,fun i => inputs (u i) (v i)⟩ 2 x (inputs (u x) (v x)) :=
    ⟨fun _ _ => rfl,fun i l => by simp [inputs,show i≠0 by omega,show i≠1 by omega]⟩
  have run := (e x _ ready).compile
  have a := (simulate_all c.machine (u x) (v x) (t (μ x))).1
  change Uniform.steps c.machine (t (μ x)) (0,inputs (u x) (v x))=_ at run
  rw [run] at a
  constructor
  · unfold Stopped
    rw [a];simp [compile,Code.machine]
  rw [translate_word,readOut,run]
  rfl

theorem Computes.stopping {out : A → Word} (h : Computes enc out) :
    Return.PolynomialTime enc out := by
  have v : Fast enc out := computes_iff.mp h
  have c : Calc (readEnv enc (fun _ => [])) out :=
    v (x:=id) (read_input enc _)
  exact run_pair (u:=enc) (v:=fun _ => []) (μ:=fun x => (enc x).length) c

theorem stops_iff {out : A → Word} :
    Return.PolynomialTime enc out ↔ Computes enc out :=
  ⟨Return.PolynomialTime.computes,Computes.stopping⟩

def Pairs (d : Word → Word → Word) :=
  ∃ (p : Program) (t : Nat → Nat), Poly t ∧ ∀ x w,
    Stopped p (t (x.length+w.length)) x w ∧ answer p (t (x.length+w.length)) x w=d x w

theorem pairs {d : Word → Word → Word}
    (h : ∀ {X : Type} {E : Env X} {v w : X → Word}, Calc E v → Calc E w →
      Calc E (fun x => d (v x) (w x))) : Pairs d := by
  let E := pairedEnv (id : Word → Word)
  have a : Calc E Prod.fst := Calc.input (i:=0) (by simp [E,pairedEnv])
    ((Small.base E.size).le (fun _ => Nat.le_add_right ..)) (fun _ => rfl)
  have b : Calc E Prod.snd := Calc.input (i:=1) (by simp [E,pairedEnv])
    ((Small.base E.size).le (fun _ => Nat.le_add_left ..)) (fun _ => rfl)
  obtain ⟨p,t,g,r⟩ := run_pair (u:=Prod.fst) (v:=Prod.snd) (μ:=E.size) (h a b)
  exact ⟨p,t,g,fun x w => r (x,w)⟩

theorem post_stops (p : Program) (h : Poly t) :
    Pairs (fun x w => answer p (t (x.length+w.length)) x w) := by
  apply pairs
  intro X E u v a b;exact pair_answer p h a b

theorem test_stops (p : Program) (h : Poly t) :
    Pairs (fun x w => [accepts p (t x.length) x w]) := by
  apply pairs
  intro X E u v a b;exact bit_after p a b (a.length.poly h)

theorem start_bit (p : Program) (n : Nat) (x w : Word) :
    accepts p n x w=(answer p n x w).headD false := by
  unfold accepts answer Tape.output Tape.read
  cases (result p n x w).right with
  | nil => rfl
  | cons b bs => cases b <;> rfl

end TM
end Uniform
