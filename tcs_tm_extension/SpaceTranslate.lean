import SpaceTape

/-! Standard deterministic polynomial space on the same finite-table
multitape semantics as the counting proofs. The space bound applies to
every tape at every time, including inputs and visited blanks. -/
namespace Uniform
open Counting
variable {X Y Z : Type} {μ : X → Nat} {f g h : X → Nat} {m n k i j : Nat}
variable {E : Env X} {G : Env Y} {F : Env Z} {r : Y → X}
variable {u v w : X → Word} {x : X} {s : Bank}
variable {a b : X → Bool}
open Wiring.Rows
variable {A B : Type} {enc : A → Word} {src : B → Word} {r₁ r₂ : A → Nat}
namespace TM
variable {p : Program} {t : Tape} {a : Action} {r₀ : Store} {b : Bool} {prog : Machine}


def SpaceDecides (enc : A → Word) (b : A → Bool) :=
  ∃ (p : Program) (q : Nat → Nat), Poly q ∧ ∀ a,
    (∀ n i, ((steps p n (initial (enc a) [])).2 i).area ≤ q (enc a).length) ∧
    ∃ n, p.length ≤ (steps p n (initial (enc a) [])).1 ∧ accepts p n (enc a) []=b a

def PSpace (L : Word → Prop) :=
  ∃ b, SpaceDecides id b ∧ ∀ x, L x ↔ b x=true

def ManyOne (L M : Word → Prop) :=
  ∃ f : Word → Word, Computes id f ∧ ∀ x, L x ↔ M (f x)

def SpaceComplete (L : Word → Prop) :=
  PSpace L ∧ ∀ M, PSpace M → ManyOne M L

namespace Fixed

def Fits (m : Nat) (b : Bank) (s : Store) := ∀ i, Keeps m (b i) (s i)
def Related (m : Nat) (c : Conf) (s : State) := s.1 = 2*c.1 ∧ Fits m c.2 s.2

theorem Fits.update {b : Bank} {s : Store} {t : Tape} {w : Word} (h : Fits m b s)
    (i : Nat) (e : Keeps m w t) : Fits m (set b i w) (change s i t) := by
  intro j
  by_cases l : j=i
  · subst j;simpa [change] using e
  simpa only [change,set,ite_eq_right l] using h j

theorem Fits.same {b : Bank} {s : Store} (h : Fits m b s) (i : Nat) (d : Nat) :
    Fits m b (change s i ((s i).apply ⟨(s i).read,.stay,d⟩)) := by
  simpa only [set_self] using h.update i ((h i).hold d)

theorem pair {b : Bank} {s : Store} (a : Inst) (h : Fits m b s) (i : Nat) (z : Space.Bound (a.next b).2 m) :
    Related m (a.next b) ((second a).fire ((first i a).fire s).2) := by
  cases a with
  | move op d =>
    cases op with
    | skip => exact ⟨rfl,(h.same 0 (2*i+1)).same 0 _⟩
    | pop j =>
      exact ⟨rfl,(h.update j ((h j).lower (2*i+1))).same j _⟩
    | push j x =>
      constructor
      · rfl
      simp only [Rule.fire,second,first,address,change_here,twice,Inst.next,Move.act]
      exact h.update j ((h j).raise _ _ _ (by simpa [Inst.next,Move.act] using z j))
  | test t u v =>
    have l := h.same t.i (2*i+1)
    constructor
    · simp only [Rule.fire,second,first,address,Inst.next,Test.on]
      rw [(l t.i).rep.read]; rfl
    exact l.same t.i _

theorem simulate {s : State} {c : Conf} (p : Machine) (h : Related m c s) (z : Space.Bound (Uniform.step p c).2 m) :
    Related m (Uniform.step p c) (steps (translate 0 p) 2 s) := by
  rcases h with ⟨e,g⟩
  cases l : p[c.1]? with
  | none =>
    have z := List.getElem?_eq_none_iff.mp l
    have endIdx : (translate 0 p)[s.1]?=none := List.getElem?_eq_none (by rw [translate_len,e];omega)
    simpa only [steps,step,endIdx,Uniform.step,l] using (show Related m c s from ⟨e,g⟩)
  | some a =>
    obtain ⟨u,v⟩ := instructions l 0
    rw [Nat.zero_add] at u
    have t : ((first c.1 a).fire s.2).1=2*c.1+1 := by
      cases a with
      | move z _ => cases z <;> rfl
      | test => rfl
    simp only [steps,step,e,u,t,v,Uniform.step,l]
    rw [Uniform.step,l] at z
    exact pair a g _ z

def compile (p : Machine) := translate 0 p

theorem simulate_all (p : Machine) (x : Word)
    (h : ∀ n, Space.Bound (Uniform.steps p n (0,inputs x [])).2 m) (n : Nat) :
    Related m (Uniform.steps p n (0,inputs x [])) (steps (compile p) (2*n) (initial x [])) := by
  induction n with
  | zero => exact ⟨rfl,fun i => beginTape (h 0 i)⟩
  | succ n ih => rw [Nat.mul_succ];exact simulate p ih (h (n+1))

theorem space_of {b₀ : A → Bool} (d : Space.Decides enc b₀) : SpaceDecides enc b₀ := by
  obtain ⟨p,q,c,g⟩ := d
  refine ⟨compile p,_,c.add (.const 3),fun a => ?_⟩
  obtain ⟨h,t,l,e⟩ := g a
  have sim := simulate_all p (enc a) h
  constructor
  · intro n i
    have u := ((sim (n/2)).2 i).bound
    rcases (show n=2*(n/2) ∨ n=2*(n/2)+1 by omega) with z|z
    · rw [z]; exact Nat.le_trans u (by omega)
    rw [z]; exact Nat.le_trans (step_space _ _ _) (Nat.add_le_add_right u 2)
  refine ⟨2*t,?_,?_⟩
  · rw [(sim t).1];simp only [compile,translate_len];omega
  have eq : (result (compile p) (2*t) (enc a) []).read = (readOut p t (enc a) []).head? :=
    ((sim t).2 2).rep.read
  rw [accepts,eq,← List.headD_eq_head?_getD]
  exact e

end Fixed
end TM
end Uniform
