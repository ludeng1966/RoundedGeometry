import RailLabels

/-! The active exponents are computed from the two endpoints
of each run. Repeated levels are discarded, as in the original plan. -/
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

def LevelsList (E : Env X) (S : X → List Nat) := Roster E (fun _ => unary) S

theorem LevelsList.view (a : LevelsList E S) : Roster E (fun _ => unary) S := a

theorem LevelsList.lift (a : LevelsList E S) (e : Ext E G r) :
    LevelsList G (fun y => S (r y)) := a.view.lift e

theorem distinct_sub (L : List Nat) : (Input.distinct L).Sublist L := by
  induction L with
  | nil => exact List.Sublist.refl _
  | cons a l ih =>
    rw [Input.distinct];dsimp only
    split
    · exact .cons _ ih
    exact .cons_cons _ ih

theorem LevelsList.clean (a : LevelsList E S) : LevelsList E (fun x => Input.distinct (S x)) := by
  apply a.view.filterBound (T:=fun _ => Input.distinct) (fun _ => distinct_sub) (fun _ => rfl)
  intro Y G r z l e _ u d
  have h : Faithful (fun _ : Y => unary) := fun _ _ _ m => by simpa using congrArg List.length m
  exact (Roster.choose (d.mem (z:=z) h u) d (d.cons (z:=z) u)).eq
    (by intro y;rw [Input.distinct];dsimp only;simp)

theorem LevelsList.erase (a : LevelsList E S) (h : ∀x,(S x).Nodup) (b : Num E f) :
    LevelsList E (fun x => (S x).erase (f x)) := by
  apply Roster.eq _ (fun x => ((h x).erase_eq_filter (f x)).symm)
  apply a.view.filter
  intro Y G r z e _ u
  exact ((Num.same (f:=z) u (b.lift e)).not).iff (by intro y;simp)

theorem LevelsList.max (a : LevelsList E S) (n : Num E f) :
    Num E (fun x => coarsest (f x) (S x)) := by
  apply a.view.fold (U:=fun x l => unary (coarsest (f x) l)) n (n.size.add a.view.data.size)
  · intro x l m
    rw [unary_len]
    rcases (coarsest_ok (f x) l).2.2 with e|e
    · omega
    have h := m.subset e
    have b : [coarsest (f x) l].Sublist (S x) := List.singleton_sublist.mpr h
    have := Block.sub unary b
    simp only [Block.cons,Block.nil,TM.wrap,List.length_append,header_length,unary_len] at this
    omega
  intro Y G r z l e _ b h
  exact Num.max (f:=z) (g:=fun y => coarsest (f (r y)) (l y)) b h

theorem Site.baseLevel (p : Site E I) (b : Binary E f) (a : ∀x,f x≤lengthY (I x)) :
    Num E (fun x => level (Front.fmt (I x)) ((extract (I x)).anchor (f x))) :=
  readLevel p.fmt (p.anchor b) (fun x => Cost.anchor_width (p.ok x) (a x))

theorem Site.scale (p : Site E I) (l : Bound E L) (m : ∀ x, L x ∈ (extract (I x)).rules)
    (b : Binary E f) (a : ∀x,f x≤lengthY (I x)) :
    Num E (fun x => (extract (I x)).scale (L x) (f x)) := by
  apply readLevel p.fmt (p.pos l m b a)
  intro x
  have t := Cost.rule_ok (p.ok x) (m x)
  unfold Cost.LegalRule Unified.limit at t
  have e := range (Front.fmt (I x)) (L x) ((extract (I x)).Y (f x))
  change (rankAt (Front.fmt (I x)) (L x) ((extract (I x)).Y (f x))).natAbs≤_
  omega

theorem Site.levels (p : Site E I) (b : Binary E f) (n : Binary E g)
    (a : ∀x, f x+g x≤lengthY (I x)) :
    LevelsList E (fun x => (extract (I x)).levelsAt (f x) (g x)) := by
  have h (x) : f x≤lengthY (I x) := by have := a x;omega
  let active := fun x (c : Rule) => decide (
    (extract (I x)).pos c (f x) ≠ (extract (I x)).pos c (f x+g x) ∧
      level (Front.fmt (I x)) ((extract (I x)).anchor (f x)) <
        (extract (I x)).scale c (f x+g x))
  have t : Roster E (fun _ => ruleCode)
      (fun x => (extract (I x)).rules.filter (active x)) := by
    apply p.rules.filter
    intro Y G r z e m u
    have q := p.lift e
    have l : Bound G z := rule_code.mp u
    have i := q.pos l m (b.lift e) (fun _ => h _)
    have j := q.pos l m ((b.add n).lift e) (fun _ => a _)
    have v := q.scale l m ((b.add n).lift e) (fun _ => a _)
    exact (((i.same j).not).and (((p.baseLevel b h).lift e).lt v)).iff (by intro y;simp [active])
  apply LevelsList.clean
  apply t.map (D:=fun _ => unary) (T:=fun x c => (extract (I x)).scale c (f x+g x))
  intro Y G r z e m u
  exact (p.lift e).scale (L:=z) (rule_code.mp u) (fun y => (List.mem_filter.mp (m y)).1)
    ((b.add n).lift e) (fun _ => a _)

end Rail
end Uniform
