import RailLeaf

/-! Extract all four cut rules of each input row. -/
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

def ruleCode (c : Rule) := c.bump::TM.wrap (intWord c.axis.a)
  (TM.wrap (intWord c.axis.b) (intWord c.w))

theorem rule_code : Calc E (fun x => ruleCode (L x)) ↔ Bound E L := by
  constructor
  · intro w
    obtain ⟨a,b⟩ := TM.split_wrap (u:=fun x => intWord (L x).axis.a)
      (v:=fun x => TM.wrap (intWord (L x).axis.b) (intWord (L x).w)) w.tail
    obtain ⟨t,r⟩ := TM.split_wrap (u:=fun x => intWord (L x).axis.b)
      (v:=fun x => intWord (L x).w) b
    exact ⟨integer.mp a,integer.mp t,integer.mp r,w.head false⟩
  exact fun h => h.bump.cons (TM.wrap_fast (integer.mpr h.left)
    (TM.wrap_fast (integer.mpr h.right) (integer.mpr h.wall)))

def four (J : Instance) (u : Row J) :=
  let v := gates J u
  [lo (box J 1) v.1.lo,hi (box J 1) v.1.hi,lo (box J 2) v.2.lo,hi (box J 2) v.2.hi]

theorem four_eq (ok : J.Legal) : (List.finRange (nRows J)).flatMap (four J)=(extract J).rules := by
  have e : (List.finRange J.body.words.length).map (J.body.words.get) = J.body.words := by
    apply List.ext_getElem (by simp)
    intro i h v;simp
  change _ = J.body.words.flatMap (Front.rows J)
  conv => rhs;arg 2;rw [← e]
  rw [List.flatMap_map]
  have w (i : Row J) : four J i=Front.rows J (J.body.words.get i) := by
    obtain ⟨u,v,t,_⟩ := (legal_parts ok).2.1 _ (List.getElem_mem i.isLt)
    simp [four,gates,t,Front.rows]
  exact congrArg (fun q : Row J → List Rule => (List.finRange _).flatMap q) (funext w)

theorem Site.rules (p : Site E I) :
    Roster E (fun _ => ruleCode) (fun x => (extract (I x)).rules) := by
  apply Roster.eq _ (fun x => four_eq (p.ok x))
  apply (Border.rowList p.count).flatMap (T:=fun x => four (I x))
  intro Y G r z e _ c
  obtain ⟨l,t,u,v⟩ := p.read (u:=z) e c
  have b := p.lift e
  have h := Roster.nil G (fun _ => ruleCode)
  have h₁ := h.cons (z:=fun y => Guards.hi (box (I (r y)) 2) (gates (I (r y)) (z y)).2.hi)
    (rule_code.mpr (b.upper 2 v))
  have h₂ := h₁.cons (z:=fun y => Guards.lo (box (I (r y)) 2) (gates (I (r y)) (z y)).2.lo)
    (rule_code.mpr (b.lower 2 u))
  have h₃ := h₂.cons (z:=fun y => Guards.hi (box (I (r y)) 1) (gates (I (r y)) (z y)).1.hi)
    (rule_code.mpr (b.upper 1 t))
  exact h₃.cons (z:=fun y => Guards.lo (box (I (r y)) 1) (gates (I (r y)) (z y)).1.lo)
    (rule_code.mpr (b.lower 1 l))

theorem readBand (p : Floating E φ) (a : Signed E z) :
    Signed E (fun x => band (φ x) (z x)) := by
  have t := (a.abs.div p.block).cast
  exact ((a.lt (.const 0)).signed (t.neg.sub (.const 1)) t).eq (by simp [band])

theorem readLevel (p : Floating E φ) (a : Signed E z)
    (h : ∀x,(z x).natAbs≤Rank.K (φ x)+1) :
    Num E (fun x => level (φ x) (z x)) :=
  (p.span.recover (a.abs.div p.block) (fun x => block_quotient (h x))).pred

theorem Bound.shade (l : Bound E L) (p : Floating E φ) (a : Signed E z) :
    Signed E (fun x => Guards.shade (φ x) (L x).axis (z x)) :=
  ((a.lt l.left).signed ((readBand p l.left).sub (.const 1))
    ((l.right.lt a).signed ((readBand p l.right).add (.const 1)) (readBand p a))).eq
    (by simp [Guards.shade])

theorem Bound.tag (l : Bound E L) (p : Floating E φ) (a : Signed E z) :
    Signed E (fun x => Guards.tag (φ x) (L x).axis (z x)) :=
  ((((((l.shade p (a.sub (.const 3))).add (l.shade p (a.sub (.const 2)))).add
    (l.shade p (a.sub (.const 1)))).add (l.shade p a)).add
    (l.shade p (a.add (.const 1)))).add (l.shade p (a.add (.const 2)))).add
    (l.shade p (a.add (.const 3)))

end Rail
end Uniform
