import RailContact

/-! The leaf's local geometry is recomputed from its offset and
row number. The virtual slice is excluded before reading its pins. -/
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

structure Seen (E : Env X) (I : X → Instance) (a : (x : X) → Tag (I x)) : Prop where
  index : Binary E (fun x => (a x).1)
  row : Num E (fun x => (a x).2.val)

theorem Seen.lift (a : Seen E I a₁) (e : Ext E G r) :
    Seen G (fun y => I (r y)) (fun y => a₁ (r y)) := ⟨a.index.lift e,a.row.lift e⟩

theorem Site.brick (p : Site E I) (v : Seen E I a₁)
    (b : ∀x, (a₁ x).1 ≤ lengthY (I x)) :
    Solid E (fun x => Front.brick (I x) (a₁ x)) := by
  obtain ⟨w,l,t,r⟩ := p.read (u:=fun x => (a₁ x).2) (.refl _) v.row
  have z x := ownsRules (p.ok x) (a₁ x).2
  apply Wiring.Frame.each (P:=fun i => Ends E (fun x => Front.brick (I x) (a₁ x) i))
  · exact ⟨p.anchor v.index,p.anchor v.index⟩
  · exact ⟨p.pos (p.lower 1 w) (fun x => (z x).1) v.index b,
      p.pos (p.upper 1 l) (fun x => (z x).2.1) v.index b⟩
  exact ⟨p.pos (p.lower 2 t) (fun x => (z x).2.2.1) v.index b,
      p.pos (p.upper 2 r) (fun x => (z x).2.2.2) v.index b⟩

theorem Site.up (p : Site E I) (v : Seen E I a₁) (b : ∀x, (a₁ x).1 ≤ lengthY (I x))
    (σ : Bool) : Bit E (fun x => Front.up (I x) σ (a₁ x)) :=
  Bit.all3 (a:=fun x i => bandOK (I x) i σ (Front.brick (I x) (a₁ x) i))
    (fun i => p.band i σ (p.brick v b i))

theorem box_bounds (ok : J.Legal) {a : Tag J} (h : a.1≤H J) (i : Fin 3) :
    let t := brick J a i
    let k := Unified.limit (fmt J)
    (-k-1≤t.a-1 ∧ t.a-1≤k) ∧ (-k-1≤t.b ∧ t.b≤k) := by
  have e := Cost.bounds ok i
  have l := (box J i).valid
  have w := brick_bounds (a:=a) h i
  unfold boundedAxis at w
  dsimp only [Unified.limit]
  have u (j : Fin 3) (y : Unified.Gate 3) :
      let s := targetSeg J a.1 j y
      s.a ≤ (box J j).b+1 ∧ (box J j).a-1≤s.b := by
    let F := fmt J
    let v := Guards.tick F (kRank J a.1)
    exact ⟨(range F (lo (box J j) y.lo) v).2,(range F (hi (box J j) y.hi) v).1⟩
  have t : (brick J a i).a ≤ (box J i).b+1 ∧ (box J i).a-1≤ (brick J a i).b := by
    apply Wiring.Frame.each (P:=fun j => (brick J a j).a ≤ (box J j).b+1 ∧
        (box J j).a-1 ≤ (brick J a j).b) _ (u 1 (gates J a.2).1) (u 2 (gates J a.2).2)
    have := anchor_ok (I:=J) h
    change kRank J a.1 ≤ _ ∧ _ ≤ kRank J a.1
    omega
  omega

theorem Site.attach (p : Site E I) (v : Seen E I a₁) (b : ∀x,(a₁ x).1≤H (I x))
    (σ c : Bool) : Bit E (fun x => belongs (I x) σ c (a₁ x)) := by
  have t := p.brick v (fun x => Nat.le_trans (b x) (Nat.le_max_right ..))
  cases σ
  · apply axes (p:=fun x i => (Front.brick (I x) (a₁ x) i).has (Front.home (I x) c i))
      (by intro x;simp [belongs])
    intro i;exact (t i).has (p.home c i)
  apply axes (p:=fun x i => decide (Unified.cut (Front.fmt (I x))
    ((Front.brick (I x) (a₁ x) i).a-1) ≤ pin (I x) c i) &&
      decide (pin (I x) c i ≤ Unified.cut (Front.fmt (I x)) (Front.brick (I x) (a₁ x) i).b))
    (by intro x;simp [belongs])
  intro i
  have h x := box_bounds (a:=a₁ x) (p.ok x) (b x) i
  exact ((p.fmt.cut ((t i).lo.sub (.const 1)) (fun x => (h x).1)).le (p.pinCoord c i)).and
    ((p.pinCoord c i).le (p.fmt.cut (t i).hi (fun x => (h x).2)))

end Rail
end Uniform
