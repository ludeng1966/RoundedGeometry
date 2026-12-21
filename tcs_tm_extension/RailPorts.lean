import RailBrick

/-! Separate the two probe ports from guard ports using the stored
tag. Neither branch receives an unchecked row index. -/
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

theorem byBit (t : Bit E a) (h : ∀ {Y : Type} {G : Env Y} {r : Y → X},
    Ext E G r → ∀ c : Bool, (∀ y,a (r y)=c) → Bit G (fun y => b (r y))) : Bit E b :=
  t.cases (h (E.restrict _) true (fun y => y.property))
    (h (E.restrict _) false (fun y => y.property))

theorem byPort (v : Calc E (fun x => Border.tag (u₁ x)))
    (pin : ∀ {Y : Type} {G : Env Y} {r : Y → X}, Ext E G r →
      ∀ c : Bool, (∀ y,u₁ (r y)=.inl c) → Bit G (fun y => b (r y)))
    (row : ∀ {Y : Type} {G : Env Y} {r : Y → X}, Ext E G r →
      ∀ (t : Bool) (i : (y : Y) → Row (I (r y))),
        (∀ y, u₁ (r y)=.inr (t,i y)) → Num G (fun y => (i y).val) → Bit G (fun y => b (r y))) :
    Bit E b := by
  apply byBit (v.head false)
  intro Y G r e p h
  apply byBit (v.tail.lift e |>.head false)
  intro Z H s w t l
  have same z := h (s z)
  cases p with
  | false =>
    apply pin (e.join w) t
    intro z
    have m := same z;have n := l z
    rcases eq : u₁ (r (s z)) with a|⟨a,i⟩ <;> simp [eq,Border.tag] at m n ⊢
    exact n
  | true =>
    have a (z : Z) : ∃ i, u₁ (r (s z))=.inr (t,i) := by
      have m := same z;have n := l z
      rcases eq : u₁ (r (s z)) with a|⟨a,i⟩ <;> simp [eq,Border.tag] at m n ⊢
      exact n
    let i := fun z => Classical.choose (a z)
    have eq z : u₁ (r (s z))=.inr (t,i z) := Classical.choose_spec (a z)
    apply row (e.join w) t i eq
    exact ((v.tail.tail).lift (e.join w)).eq (by intro z;rw [eq];rfl)

def pointAt (I : Instance) (j : Nat) (u : Boundary I) := Slices.place j (j+1) u

theorem node_row (j : Nat) (u : Strand J) :
    pointAt J j (.inr u) = .inr (shift j u) := place_row j u

theorem next_le (h : j<lengthY J) (t : Bool) : j+t.toNat ≤ lengthY J := by
  cases t <;> simp <;> omega

theorem seenAt (b : Binary E f) (t : Bool) (v : Num E (fun x => (r₁ x).val)) :
    Seen E I (fun x => shift (f x) (t,r₁ x)) := ⟨b.add (.const t.toNat),v⟩

theorem Site.live (p : Site E I) (j : Binary E f) (h : ∀ x,f x<lengthY (I x))
    (σ : Bool) (v : Calc E (fun x => Border.tag (u₁ x))) :
    Bit E (fun x => liveRead (p.ok x) ((extract (I x)).seam (f x)) σ (u₁ x)) := by
  apply byPort (I:=I) (u₁:=u₁) v
  · intro Y G r e c q
    exact ((p.lift e).livePin σ c).eq (by intro y;rw [q];rfl)
  intro Y G r e t i m b
  have a := seenAt (I:=fun y => I (r y)) (r₁:=i) (j.lift e) t b
  apply ((a.index.le (p.lift e).height).and
    ((p.lift e).up a (fun y => next_le (h _) t) σ)).iff
  intro y
  rw [m,liveRead_iff (p.ok _) (h _) σ,place_row]
  simp [present]

end Rail
end Uniform
