import RailCursor

/-! Binary search for the next change of any monotone label.
Instances use either the guard labels or a lattice phase. -/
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

structure Labels (E : Env X) (label : X → Nat → Nat) (k : X → Nat) : Prop where
  rise : ∀ x, Rising (label x)
  eq : ∀ {Y : Type} {G : Env Y} {r : Y → X} {i j : Y → Nat}, Ext E G r →
    Binary G i → Binary G j → (∀ y, i y ≤ k (r y)) → (∀ y,j y ≤ k (r y)) →
    Bit G (fun y => decide (label (r y) (i y) = label (r y) (j y)))

theorem Labels.lift (p : Labels E label h) (e : Ext E G r) :
    Labels G (fun y => label (r y)) (fun y => h (r y)) :=
  ⟨fun _ => p.rise _,fun t => p.eq (e.join t)⟩

theorem seek_iff {p : Nat → Nat} (h : Rising p) (a n v : Nat) (b : 0<v ∧ v≤n) :
    p (a+v)=p a ↔ v ≤ (seekBy p a n).1 := by
  let q := fun i => decide (p (a+i+1)=p a)
  have m (i j) (t : i≤j) (_ : j<n) (g : q j=true) : q i=true := by
    have := h a (a+i+1) (by omega)
    have := h (a+i+1) (a+j+1) (by omega)
    simp only [q,decide_eq_true_eq] at g ⊢;omega
  have w := (prefix_ok q n m).2.2 (v-1) (by omega)
  change v-1 < (seekBy p a n).1 ↔ q (v-1)=true at w
  simp only [q,decide_eq_true_eq,show a+(v-1)+1=a+v by omega] at w
  omega

theorem Labels.seek (p : Labels E label h) (a : Binary E f) (n : Binary E g)
    (v : ∀ x, f x+g x ≤ h x) :
    Binary E (fun x => (seekBy (label x) (f x) (g x)).1) := by
  apply Binary.search n (fun x => (seek_ok _ (p.rise x) _ _).1)
  intro Y G r w e b t
  have i := a.lift e
  apply (p.eq e (i.add b) i (by intro y;have := v (r y);have := t y;omega)
    (by intro y;have := v (r y);omega)).iff
  intro y
  simp only [decide_eq_true_eq]
  exact seek_iff (p.rise _) _ _ _ (t y)

theorem Site.labels (p : Site E I) :
    Labels E (fun x => (extract (I x)).score) (fun x => H (I x)) := by
  refine ⟨fun x _ _ l => ((extract (I x)).order l).1,?_⟩
  intro Y G r i j e a b l t
  exact (p.lift e).same a b (fun y => Nat.le_trans (l y) (Nat.le_max_right ..))
    (fun y => Nat.le_trans (t y) (Nat.le_max_right ..))

theorem phaseRead (p : Num E f) (y : Signed E z) :
    Signed E (fun x => Wiring.Phase.phase (Wiring.Frame.pow2 (f x)) (z x)) := by
  have t := p.powInt
  apply (((Signed.const 2).mul (y.div t)).add
    (((y.mod t).same (.const 0)).signed (.const 0) (.const 1))).eq
  intro x;simp [Wiring.Phase.phase,Wiring.Frame.pow2,Int.dvd_iff_emod_eq_zero]

theorem Site.grid (p : Site E I) (a : Binary E f) (t : Num E g) (v : ∀ x,f x≤H (I x)) :
    Labels E (fun x => (extract (I x)).lattice (f x) (g x)) (fun x => H (I x)) := by
  have c := phaseRead t (p.anchorTick a (fun x => Nat.le_trans (v x) (Nat.le_max_right ..)))
  refine ⟨fun x => lattice_rise (extract (I x)) (f x) (g x),?_⟩
  intro Y G r i j e u b l m
  have read {k : Y → Nat} (b : Binary G k) (h : ∀y, k y≤ H (I (r y))) :=
    ((phaseRead (t.lift e) ((p.lift e).anchorTick b
      (fun y => Nat.le_trans (h y) (Nat.le_max_right ..)))).sub (c.lift e)).toNat
  exact (read u l).same (read b m)

end Rail
end Uniform
