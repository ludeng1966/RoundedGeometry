import RailPins

/-! The full incident-star test, including the strict box test on the
interior track. All three axes are checked at their physical cuts. -/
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

theorem axes {p : X → Fin 3 → Bool} {b : X → Bool} (e : ∀ x, (∀i,p x i=true) ↔ b x=true)
    (a : ∀ i,Bit E (fun x => p x i)) : Bit E b :=
  (Bit.all3 a).iff (by intro x;simpa using e x)

theorem Site.star (p : Site E I) (c : Bool) :
    Bit E (fun x => (Front.star (I x) c).all (Front.model (I x))) := by
  simp only [Front.star,List.all_flatMap,List.all_map,Function.comp_def]
  apply (p.incident c 0).all
  intro Y G r y e b t
  apply ((p.incident c 1).lift e).all
  intro Z H s x d _ v
  apply ((p.incident c 2).lift (e.join d)).all
  intro W B u z l _ w
  have a := (p.lift ((e.join d).join l))
  apply a.model (V:=fun i => Wiring.Frame.triple (y (s (u i))) (x (u i)) (z i))
  · exact Wiring.Frame.each (P:=fun j =>
      Signed B (fun i => Wiring.Frame.triple (y (s (u i))) (x (u i)) (z i) j))
      ((integer.mp t).lift (d.join l)) ((integer.mp v).lift l) (integer.mp w)
  intro i
  exact choice_range (a.ok i) c 0 (b _)

theorem Site.livePin (p : Site E I) (σ c : Bool) :
    Bit E (fun x => pinOK (I x) σ c) := by
  cases σ
  · apply p.model (V:=fun x => Front.home (I x) c) (p.home c)
    intro x
    have l := home_range (p.ok x) c 0
    unfold Wiring.Frame.FiniteRank at l
    omega
  have b := p.pinCoord c
  apply (Bit.and (a:=fun x => decide (∀ i, (I x).body.lo i < pin (I x) c i ∧
    pin (I x) c i < (I x).body.hi i)) _ (p.star c))
  apply axes (p:=fun x i => decide ((I x).body.lo i < pin (I x) c i) &&
    decide (pin (I x) c i < (I x).body.hi i)) (by intro x;simp)
  intro i
  exact ((p.lo i).lt (b i)).and ((b i).lt (p.hi i))

end Rail
end Uniform
