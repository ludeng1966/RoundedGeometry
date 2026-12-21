import RailPorts

/-! Exact leaf tabulation with both endpoints screened before the
contact or attachment test. -/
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
variable {c : Bool} {V : X → VecD Int 3} {A B : X → RN.Seg}
variable {P Q : X → RN.Box 3} {a₁ a₂ : (x : X) → Tag (I x)}
variable {u₁ u₂ : (x : X) → Boundary (I x)} {ok : ∀ x,(I x).Legal}

theorem attachedIndex {j : Nat} {t : Bool} {v : Row J} {u : Boundary J}
    (h : present J σ (pointAt J j u)) (e : u=.inr (t,v)) :
    (shift j (t,v)).1≤H J := by
  rw [e,node_row,present] at h
  exact h.1

theorem Site.connected (p : Site E I) (j : Binary E f) (σ : Bool)
    (u : Calc E (fun x => Border.tag (u₁ x))) (v : Calc E (fun x => Border.tag (u₂ x)))
    (l : ∀x,present (I x) σ (pointAt (I x) (f x) (u₁ x)))
    (r : ∀x,present (I x) σ (pointAt (I x) (f x) (u₂ x))) :
    Bit E (fun x => connects (I x) σ (pointAt (I x) (f x) (u₁ x))
      (pointAt (I x) (f x) (u₂ x))) := by
  apply byPort (I:=I) (u₁:=u₁) u
  · intro Y G s e c a
    apply byPort (I:=fun y => I (s y)) (u₁:=fun y => u₂ (s y)) (v.lift e)
    · intro Z H i d k w
      exact (Bit.const (c==k)).eq (by intro z;rw [a,w];rfl)
    intro Z H i d t n w b
    have j' := seenAt (I:=fun z => I (s (i z))) (r₁:=n) (j.lift (e.join d)) t b
    exact ((p.lift (e.join d)).attach j' (fun z => attachedIndex (r _) (w z)) σ c).eq
      (by intro z;rw [a,w,node_row];rfl)
  intro Y G s e c m a b
  have j₁ := seenAt (I:=fun y => I (s y)) (r₁:=m) (j.lift e) c b
  apply byPort (I:=fun y => I (s y)) (u₁:=fun y => u₂ (s y)) (v.lift e)
  · intro Z H i d k w
    exact ((p.lift (e.join d)).attach (j₁.lift d)
      (fun z => attachedIndex (l _) (a (i z))) σ k).eq (by intro z;rw [a,w,node_row];rfl)
  intro Z H i d t n w v'
  have j₂ := seenAt (I:=fun z => I (s (i z))) (r₁:=n) (j.lift (e.join d)) t v'
  have P := (p.lift (e.join d)).brick (j₁.lift d)
    (fun z => Nat.le_trans (attachedIndex (l _) (a (i z))) (Nat.le_max_right ..))
  have Q := (p.lift (e.join d)).brick j₂
    (fun z => Nat.le_trans (attachedIndex (r _) (w z)) (Nat.le_max_right ..))
  exact (P.contact Q σ).eq (by intro z;rw [a,w,node_row,node_row];rfl)

theorem Site.test (p : Site E I) (j : Binary E f) (h : ∀ x,f x<lengthY (I x))
    (σ : Bool) (u : Calc E (fun x => Border.tag (u₁ x))) (v : Calc E (fun x => Border.tag (u₂ x))) :
    Bit E (fun x => Front.test (p.ok x) σ ((extract (I x)).seam (f x)) (u₁ x) (u₂ x)) := by
  let good := fun x => liveRead (p.ok x) ((extract (I x)).seam (f x)) σ (u₁ x) &&
    liveRead (p.ok x) ((extract (I x)).seam (f x)) σ (u₂ x)
  have a : Bit E good := (p.live j h σ (u₁:=u₁) u).and (p.live j h σ (u₁:=u₂) v)
  apply a.cases
  · let e := E.restrict (fun x => good x=true)
    have z (x : {x // good x=true}) := Bool.and_eq_true_iff.mp x.property
    apply ((p.lift e).connected (j.lift e) σ (u₁:=fun x : {x // good x=true} => u₁ x.val) (u₂:=fun x : {x // good x=true} => u₂ x.val)
      (u.lift e) (v.lift e)
      (fun x => (liveRead_iff (p.ok _) (h _) σ _).mp (z x).1)
      (fun x => (liveRead_iff (p.ok _) (h _) σ _).mp (z x).2)).iff
    intro x
    simp only [Front.test,Bool.and_eq_true,(z x).1,(z x).2,true_and,linkRead_iff (p.ok _) (h _) σ]
    rfl
  apply (Bit.const false).eq
  intro x
  have z := x.property
  unfold good at z
  simp only [Front.test,← Bool.and_assoc,z,Bool.false_and]

theorem Site.leaf (p : Site E I) (j : Binary E f) (h : ∀ x,f x<lengthY (I x))
    (k : Num E g) (σ : Bool) :
    Border.Saved E g (fun x => some (Front.leaf (p.ok x) σ ((extract (I x)).seam (f x)))) := by
  apply Border.Saved.some k
  constructor
  · have ports := Border.portList p.count
    apply ports.saturate (Border.portFaith _)
    apply ports.table
    intro Y G r l t e u v
    exact (p.lift e).test (j.lift e) (fun _ => h _) σ (u₁:=l) (u₂:=t) u v
  exact (Binary.const 0).eq (fun _ => (Nat.zero_mod _).symm)

end Rail
end Uniform
