import NandLayout

/-! Composition at arbitrary starting offsets, so a right child
does not need access to any of the left child's scratch wires. -/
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

def pairGates (P Q : Site S → Gates) (m n d l : Nat) (p : Site S) (i : Nat) :=
  if i<m then P p i else if i<m+n then Q p (i-m)
  else (base d p+l+m-1,base d p+l+m+n-1)

theorem pair_first (P Q : Site S → Gates) (m n d l : Nat) (p : Site S) (w : Bits) :
    run (pairGates P Q m n d l p) (base d p+l) w m = run (P p) (base d p+l) w m :=
  run_eq _ _ (fun _ h => ite_eq_left h)

theorem pair_body (P Q : Site S → Gates) (m n d l : Nat) (p : Site S) (w : Bits) :
    run (pairGates P Q m n d l p) (base d p+l) w (m+n) =
      run (Q p) (base d p+(l+m)) (run (P p) (base d p+l) w m) n := by
  rw [run_split,pair_first,Nat.add_assoc]
  apply run_eq
  intro j h
  simp [pairGates,h];omega

theorem together (p : Block S m c₁ d l P) (q : Block S n c₂ d (l+m) Q)
    (a : 0<m) (b : 0<n) (h : 0<d) :
    Block S (m+n+1) (fun x v => !(c₁ x v && c₂ x v)) d l (pairGates P Q m n d l) := by
  constructor
  · intro x j y
    unfold pairGates
    split
    · exact p.legal x j (by omega)
    split
    · have t := q.legal x (j-m) (by omega)
      rwa [show base d x+(l+m)+(j-m) = base d x+l+j by omega] at t
    dsimp;omega
  · intro X E z f
    refine ⟨?_⟩
    intro Y G r j e g t
    have l₁ := p.uniform f
    have l₂ := q.uniform f
    have u := g.lt (.const m)
    have v := g.lt (.const (m+n))
    have both (pr : Nat × Nat → Nat)
        (either : ∀ {Z : Type} {H : Env Z} {w : Z → Nat × Nat},
          Num H (fun y => (w y).1) ∧ Num H (fun y => (w y).2) → Num H (fun y => pr (w y)))
        (last : ∀ {Z : Type} {H : Env Z} {w : Z → Nat}, Num H w →
          Num H (fun y => pr (w y+m-1,w y+m+n-1))) :
        Num G (fun y => pr (pairGates P Q m n d l (z (r y)) (j y))) := by
      apply u.branch
      · let w := G.restrict (fun y => decide (j y<m)=true)
        have k := l₁.get (e.join w) (g.lift w) (fun y => of_decide_eq_true y.property)
        apply (either (w:=fun y => P (z (r y.val)) (j y.val)) k).eq
        intro y; simp [pairGates,of_decide_eq_true y.property]
      let w := G.restrict (fun y => decide (j y<m)=false)
      apply (v.lift w).branch
      · let t := (G.whereOn (fun y => decide (j y<m)=false)).restrict
          (fun y => decide (j y.val<m+n)=true)
        have k := l₂.get ((e.join w).join t) ((g.lift (w.join t)).sub (.const m))
          (by intro y; have := of_decide_eq_true y.property;have := of_decide_eq_false y.val.property;omega)
        apply (either (w:=fun y => Q (z (r y.val.val)) (j y.val.val-m)) k).eq
        intro y; simp [pairGates,of_decide_eq_false y.val.property,of_decide_eq_true y.property]
      let t := (G.whereOn (fun y => decide (j y<m)=false)).restrict
          (fun y => decide (j y.val<m+n)=false)
      apply (last (((f.lift ((e.join w).join t)).base d).add (.const l))).eq
      intro y; simp [pairGates,of_decide_eq_false y.val.property,of_decide_eq_false y.property]
    exact ⟨both Prod.fst (fun p => p.1) (fun t => (t.add (.const m)).pred),
      both Prod.snd (fun p => p.2) (fun t => ((t.add (.const m)).add (.const n)).pred)⟩
  intro x v w g
  let A := run (P x) (base d x+l) w m
  let B := run (Q x) (base d x+(l+m)) A n
  have good : matchAt x d v A := by
    intro i j
    exact (run_before _ _ _ _ (show link d x i < base d x+l from
      Nat.lt_of_lt_of_le (link_before j h) (Nat.le_add_right ..))).trans (g i j)
  have left : B (base d x+l+m-1) = c₁ x v :=
    (run_before _ _ _ _ (by omega : base d x+l+m-1<base d x+(l+m))).trans (p.result x v w g)
  have right : B (base d x+l+m+n-1) = c₂ x v := by
    rw [Nat.add_assoc (base d x) l m];exact q.result x v A good
  rw [run,pair_body,show base d x+l+(m+n+1)-1=base d x+l+(m+n) by omega]
  have last : pairGates P Q m n d l x (m+n)=(base d x+l+m-1,base d x+l+m+n-1) := by
    simp [pairGates];omega
  rw [last]
  change put _ (output B _ _) B _=_
  simp [put,output,left,right]

theorem Built.nand (x : Built c₁) (y : Built c₂) :
    Built (fun p v => !(c₁ p v && c₂ p v)) := by
  obtain ⟨m,a,t⟩ := x;obtain ⟨n,b,u⟩ := y
  refine ⟨m+n+1,by omega,fun d h l => ?_⟩
  obtain ⟨P,p⟩ := t d h l
  obtain ⟨Q,q⟩ := u d h (l+m)
  exact ⟨_,together p q a b h⟩

end Layout
end Uniform
