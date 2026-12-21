import RailCuts

/-! Polynomial-time enumeration of the incident ranks of a probe.
Equality at a rounding wall contributes both neighbors. -/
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

def intWord (z : Int) := TM.wrap (binary z.toNat) (binary (-z).toNat)

theorem number (a : Calc E (fun x => binary (f x))) : Binary E f :=
  ⟨_,a,fun _ => binary_ok _⟩

theorem integer : Calc E (fun x => intWord (z x)) ↔ Signed E z := by
  constructor
  · intro h
    obtain ⟨p,q⟩ := TM.split_wrap (u:=fun x => binary (z x).toNat)
      (v:=fun x => binary (-(z x)).toNat) h
    exact ⟨number p,number q⟩
  exact fun h => TM.wrap_fast h.1.write h.2.write

theorem Site.pinCoord (p : Site E I) (c : Bool) :
    Reader.Coord E (fun x => pin (I x) c) := by
  cases c
  · exact p.src
  exact p.dst

theorem Site.home (p : Site E I) (c : Bool) (i : Fin 3) :
    Signed E (fun x => Front.home (I x) c i) :=
  quick p.fmt (p.pinCoord c i)

theorem home_range (h : J.Legal) (c : Bool) (i : Fin 3) :
    Wiring.Frame.FiniteRank (fmt J) (home J c i) := by
  unfold home
  rw [Unified.quick_eq]
  exact (Unified.inside_iff ..).mp (pin_data h c i).2.2

theorem Site.incident (p : Site E I) (c : Bool) (i : Fin 3) :
    Roster E (fun _ => intWord) (fun x => choices (Front.fmt (I x)) (pin (I x) c i)) := by
  have t := p.home c i
  have u (x) := home_range (p.ok x) c i
  unfold Wiring.Frame.FiniteRank at u
  have a := (p.pinCoord c i).same (p.fmt.cut (t.sub (.const 1)) (by
    intro x;unfold Unified.limit;have := u x;omega))
  have b := (p.pinCoord c i).same (p.fmt.cut t (by
    intro x;unfold Unified.limit;have := u x;omega))
  have l := Roster.nil E (fun _ => intWord)
  have s := l.cons (z:=fun x => Front.home (I x) c i-1) (integer.mpr (t.sub (.const 1)))
  have r := l.cons (z:=fun x => Front.home (I x) c i+1) (integer.mpr (t.add (.const 1)))
  apply ((Roster.choose a s (Roster.choose b r l)).cons (z:=fun x => Front.home (I x) c i)
    (integer.mpr t)).eq
  intro x
  simp only [choices,Front.home]
  grind

theorem choice_range (h : J.Legal) (c : Bool) (i : Fin 3) {j : Int}
    (m : j ∈ choices (fmt J) (pin J c i)) :
    j.natAbs ≤ Rank.K (fmt J)+1 := by
  have u := home_range h c i
  unfold Wiring.Frame.FiniteRank home at u
  unfold choices at m
  dsimp only at m
  split at m <;> (try split at m) <;> simp at m <;> omega

def ranks (E : Env X) (V : X → VecD Int 3) := ∀ i, Signed E (fun x => V x i)

theorem ranks.lift (v : ranks E V) (e : Ext E G r) : ranks G (fun y => V (r y)) :=
  fun i => (v i).lift e

theorem Site.model (p : Site E I) (v : ranks E V)
    (b : ∀x, (V x 0).natAbs ≤ Rank.K (Front.fmt (I x))+1) :
    Bit E (fun x => Front.model (I x) (V x)) := by
  have t := tick p.fmt (v 0) b
  apply (Border.rowList p.count).any (p:= fun x i =>
    gateTest (I x) 1 (gates (I x) i).1 (V x) && gateTest (I x) 2 (gates (I x) i).2 (V x))
  intro Y G r j e _ w
  obtain ⟨a,b,c,d⟩ := p.read (u:=j) e w
  have s := p.lift e
  have m (y) := ownsRules (s.ok y) (j y)
  have h₁ := (s.lower 1 a).rank s.fmt (t.lift e) (fun y => Cost.rule_ok (s.ok y) (m y).1)
  have h₂ := (s.upper 1 b).rank s.fmt (t.lift e) (fun y => Cost.rule_ok (s.ok y) (m y).2.1)
  have h₃ := (s.lower 2 c).rank s.fmt (t.lift e) (fun y => Cost.rule_ok (s.ok y) (m y).2.2.1)
  have h₄ := (s.upper 2 d).rank s.fmt (t.lift e) (fun y => Cost.rule_ok (s.ok y) (m y).2.2.2)
  have l := (v 1).lift e
  have q := (v 2).lift e
  apply (((h₁.le l).and (l.le h₂)).and ((h₃.le q).and (q.le h₄))).iff
  intro y;simp [gateTest]

end Rail
end Uniform
