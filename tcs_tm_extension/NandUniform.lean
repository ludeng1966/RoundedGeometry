import NandProgram

/-! A uniform random-access description of an acyclic list of gates
yields a machine writing its full ordered 3-CNF in polynomial time. -/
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

theorem Visible.lift {mark : X → Mark} (p : Visible E mark) (e : Ext E G r) :
    Visible G (fun y => mark (r y)) := ⟨p.1.lift e,p.2.lift e⟩

theorem Visible.eq {m₁ m₂ : X → Mark} (p : Visible E m₁) (h : ∀ x, m₁ x = m₂ x) :
    Visible E m₂ := funext h ▸ p

theorem Visible.branch {m₁ : X → Mark} (p : Bit E a)
    (yes : Visible (E.whereOn (fun x => a x = true)) (fun x => m₁ x))
    (no : Visible (E.whereOn (fun x => a x = false)) (fun x => m₁ x)) :
    Visible E m₁ := ⟨p.branch yes.1 no.1,p.branch yes.2 no.2⟩

theorem rule_visible {b x y c i : X → Nat} (u : Num E b) (l : Num E x) (r : Num E y)
    (p : Num E c) (q : Num E i) :
    Visible E (fun z => rule (b z) (x z) (y z) (c z) (i z)) := by
  have a := p.zeroTest
  have k := p.same (.const 1)
  have j := q.same (.const 1)
  have d := q.zeroTest
  refine ⟨(a.choose (d.choose l (j.choose r u)) (d.choose (k.choose l r) u)).eq ?_,
    a.not.eq ?_⟩
  · intro z; simp [rule];split <;> rfl
  intro z;by_cases h : c z=0 <;> simp [rule,h]

structure Regular (E : Env X) (f : X → Nat) (R : X → Gates) : Prop where
  get : ∀ {Y : Type} {G : Env Y} {r : Y → X} {j : Y → Nat},
    Ext E G r → Num G j → (∀ y, j y < f (r y)) →
    Num G (fun y => (R (r y) (j y)).1) ∧ Num G (fun y => (R (r y) (j y)).2)

def snapshot (R : Gates) (n k : Nat) (h : Earlier R n k) (p : 0<n+k) :=
  formula (asNet R n k h) ⟨n+k-1,by omega⟩

theorem snapshot_count (R : Gates) (n k : Nat) (h : Earlier R n k) (p : 0<n+k) :
    (snapshot R n k h p).K = count n (fun v => run R n v k (n+k-1)) := by
  rw [snapshot,parsimonious,accepted]
  simp only [net_eval]

theorem snapshot_fast {R : X → Gates} (a : Num E f) (b : Num E g) (m : Regular E g R)
    (h : ∀ x, Earlier (R x) (f x) (g x)) (p : ∀ x, 0<f x + g x) :
    Formula E (fun x => snapshot (R x) (f x) (g x) (h x) (p x)) := by
  have t := (Num.const 3).mul b
  refine ⟨a.add b,t.succ.eq (fun x => by simp [snapshot,formula,clauses]),?_⟩
  intro Y G r c i e u v _ _
  apply Visible.branch (u.lt (t.lift e))
  · let z := G.restrict (fun y => decide (c y < 3*g (r y))=true)
    have l := u.lift z
    have k := l.div (.const 3) (fun _ => by decide)
    have d := l.mod (.const 3) (fun _ => by decide)
    have j := m.get (e.join z) k (by
      intro y; have := of_decide_eq_true y.property;omega)
    apply (rule_visible ((a.lift (e.join z)).add k) j.1 j.2 d (v.lift z)).eq
    intro y
    have s := of_decide_eq_true y.property
    simp only [snapshot,formula,clauses,ite_eq_left s]
    exact (table_read _ _ _ _ s _).symm
  let z := G.restrict (fun y => decide (c y < 3*g (r y))=false)
  have q : Visible (G.whereOn (fun y => decide (c y < 3*g (r y))=false))
      (fun y => ⟨f (r y)+g (r y)-1,true⟩) :=
    ⟨((a.add b).lift (e.join z)).pred,.const _⟩
  apply q.eq; intro y
  have s := of_decide_eq_false y.property
  simp only [snapshot,formula,clauses,ite_eq_right s]

end Uniform
