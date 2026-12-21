import RailRules

/-! Equality of monotone scores is tested by the tuple of all
underlying labels. This avoids building any table indexed by all ranks. -/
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

theorem Site.flanks (p : Site E I) (c : Bool) :
    Roster E (fun _ => binary) (fun x => Front.flanks (I x) (Front.pin (I x) c 0)) := by
  have u := p.home c 0
  have v := p.pinCoord c 0
  have h (x) := home_range (p.ok x) c 0
  unfold Wiring.Frame.FiniteRank at h
  have a := v.same (p.fmt.cut (u.sub (.const 1)) (by
    intro x;unfold Unified.limit;have := h x;omega))
  have b := v.same (p.fmt.cut u (by intro x;unfold Unified.limit;have := h x;omega))
  have t := a.signed (u.sub (.const 1)) (b.signed (u.add (.const 1)) u)
  let z := fun x => Front.home (I x) c 0
  let y := fun x => Front.pin (I x) c 0
  let F := fun x => Front.fmt (I x)
  let j := fun x => if y x = Unified.cut (F x) (z x-1) then z x-1 else
      if y x = Unified.cut (F x) (z x) then z x+1 else z x
  have w : Signed E j := t.eq (by simp [j,y,z,F])
  have l := p.left 0
  have s := (Roster.nil E (fun _ => binary)).cons (z:=fun x => (j x-(box (I x) 0).a).toNat)
    ((w.sub l).toNat.write)
  exact s.cons (z:=fun x => (z x-(box (I x) 0).a).toNat) ((u.sub l).toNat.write)

theorem Site.marks (p : Site E I) :
    Roster E (fun _ => binary) (fun x => (extract (I x)).marks) :=
  (((p.flanks false).append (p.flanks true)).cons (z:=fun x => H (I x)) p.height.write).cons
    (z:=fun _ => 0) (.const _)

theorem pinIndex (a : Binary E f) (b : Binary E g) : Num E (fun x => Input.pin (f x) (g x)) :=
  ((a.lt b).choose (.const 0) ((a.same b).choose (.const 1) (.const 2))).eq (by simp [Input.pin])

theorem sameScore (g : Input) (i j : Nat) :
    g.score i=g.score j ↔ g.block i=g.block j ∧
      (∀ c ∈ g.rules, g.color c i=g.color c j) ∧
      (∀ m ∈ g.marks, Input.pin i m=Input.pin j m) := by
  constructor
  · intro e
    rcases Nat.le_total i j with l|l
    · exact (g.order l).2 e
    obtain ⟨h,m,p⟩ := (g.order l).2 e.symm
    exact ⟨h.symm,fun _ a => (m _ a).symm,fun _ a => (p _ a).symm⟩
  rintro ⟨h,v,p⟩
  have a := List.map_congr_left (f:=g.change i) (g:=g.change j)
    (fun c e => by rw [Input.change,Input.change,v c e])
  simp only [score,Input.sum,h,a,List.map_congr_left p]

theorem Site.same (p : Site E I) (a : Binary E f) (b : Binary E g)
    (l : ∀x,f x≤lengthY (I x)) (v : ∀x,g x≤lengthY (I x)) :
    Bit E (fun x => decide ((extract (I x)).score (f x)=(extract (I x)).score (g x))) := by
  have h := (readBand p.fmt (p.anchor a)).same (readBand p.fmt (p.anchor b))
  have t : Bit E (fun x => (extract (I x)).rules.all fun c =>
      decide ((extract (I x)).color c (f x)=(extract (I x)).color c (g x))) := by
    apply p.rules.all
    intro Y G r z e m u
    have j := (rule_code (L:=z)).mp u
    have q := p.lift e
    exact (j.tag q.fmt (q.pos j m (a.lift e) (fun _ => l _))).same
      (j.tag q.fmt (q.pos j m (b.lift e) (fun _ => v _)))
  have q : Bit E (fun x => (extract (I x)).marks.all fun m =>
      decide (Input.pin (f x) m=Input.pin (g x) m)) := by
    apply p.marks.all
    intro Y G r z e _ u
    exact (pinIndex (a.lift e) (number u)).same (pinIndex (b.lift e) (number u))
  apply (h.and (t.and q)).iff
  intro x;simp only [Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,sameScore]
  rfl

end Rail
end Uniform
