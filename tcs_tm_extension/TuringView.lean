import TuringSymbols

/-! A single program uses finitely many tapes and has finitely
many possible jump destinations. One transition is a uniform
calculation on the serialized configuration. -/
namespace Uniform
open Counting
variable {X Y Z : Type} {μ : X → Nat} {f g h : X → Nat} {m n k i j : Nat}
variable {E : Env X} {G : Env Y} {F : Env Z} {r : Y → X}
variable {u v w : X → Word} {x : X} {s : Bank}
variable {a b : X → Bool}
open Wiring.Rows
variable {A B : Type} {enc : A → Word} {src : B → Word} {r₁ r₂ : A → Nat}
namespace TM
variable {p : Program} {t : Tape} {act : Action} {r₀ : Store} {β : Bool} {prog : Machine}
variable {l₁ l₂ : X → List Sym} {τ τ' τ₀ : X → Tape} {z : X → Sym} {c : X → State}

def endAddr (r : Rule) :=
  (r.delta none).dest + (r.delta (some false)).dest + (r.delta (some true)).dest
def limit (p : Program) := (p.map endAddr).sum
def tapes (p : Program) := 3+(p.map Rule.tape).sum

theorem rule_bound {d : Rule} (e : d∈p) (o : Sym) :
    d.tape < tapes p ∧ (d.delta o).dest ≤ limit p := by
  induction p with
  | nil => simp at e
  | cons b p ih =>
    simp only [List.mem_cons] at e
    simp only [tapes,limit,List.map_cons,List.sum_cons] at *
    rcases e with rfl|e
    · unfold endAddr
      cases o with
      | none => omega
      | some a => cases a <;> omega
    have := ih e
    omega

theorem steps_pc (p : Program) (t : Nat) (x w : Word) :
    (steps p t (initial x w)).1 ≤ limit p := by
  induction t with
  | zero => exact Nat.zero_le _
  | succ t ih =>
    rw [steps,step]
    cases e : p[(steps p t (initial x w)).1]? with
    | none => exact ih
    | some d => exact (rule_bound (List.mem_of_getElem? e) _).2

structure View (E : Env X) (n : Nat) (c : X → State) : Prop where
  pc : Num E (fun x => (c x).1)
  state : ∀ i, i<n → Shown E (fun x => (c x).2 i)

theorem View.eq {c' : X → State} (h : View E n c) (a : ∀ x, c x = c' x) :
    View E n c' := funext a ▸ h

theorem View.ite {c' : X → State} (h : Bit E a) (s : View E n c) (t : View E n c') :
    View E n (fun x => if a x then c x else c' x) := by
  refine ⟨(h.choose s.pc t.pc).eq (by intro x;cases a x <;> simp),fun i e => ?_⟩
  have r := Shown.ite h (s.state i e) (t.state i e)
  refine Eq.mp (congrArg (Shown E) (funext ?_)) r
  intro x;cases a x <;> simp

theorem View.fire (h : View E n c) (d : Rule) (l : d.tape<n) :
    View E n (fun x => d.fire (c x).2) := by
  have t := h.state d.tape l
  refine ⟨t.right.head.map (fun s => (d.delta s).dest),fun i b => ?_⟩
  by_cases e : i=d.tape
  · subst i;simpa only [Rule.fire,change_here] using t.delta d.delta
  simpa only [Rule.fire,change,ite_eq_right e] using h.state i b

theorem View.partial (h : View E (tapes p) c) (k : Nat) (l : k≤p.length) :
    View E (tapes p) (fun x => if (c x).1<k then step p (c x) else c x) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    have z : k < p.length := l
    have a := h.fire p[k] (rule_bound (List.getElem_mem z) none).1
    apply (View.ite (h.pc.same (.const k)) a (ih (by omega))).eq
    intro x
    by_cases e : (c x).1=k
    · simp [e,step,List.getElem?_eq_getElem z]
    simp [e,show (c x).1<k+1 ↔ (c x).1<k by omega]

theorem View.step (h : View E (tapes p) c) : View E (tapes p) (fun x => TM.step p (c x)) := by
  apply (h.partial _ (Nat.le_refl _)).eq
  intro x
  split
  · rfl
  rename_i l
  rw [TM.step,List.getElem?_eq_none (Nat.le_of_not_lt l)]

theorem start_view (p : Program) (q : Calc E u) (r : Calc E w) :
    View E (tapes p) (fun x => initial (u x) (w x)) := by
  refine ⟨.const 0,fun i _ => ?_⟩
  apply start_known (w:=fun x => inputs (u x) (w x) i)
  unfold inputs
  by_cases e : i=0
  · simpa [e] using q
  by_cases b : i=1
  · simpa [b] using r
  simpa [e,b] using Calc.nil E

end TM
end Uniform
