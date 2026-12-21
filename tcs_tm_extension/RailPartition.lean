import RailRunCode

/-! Both the initial maximal partition and the partitions on the
coarser grids are computed in polynomial time. -/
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

theorem Labels.partition (p : Labels E label h) (a : Binary E f) (n : Binary E g)
    (d : Num E k₁) (v : ∀ x, f x+g x ≤ h x) :
    Roster E (fun _ => runWord) (fun x => partitionBy (label x) (k₁ x) (f x) (g x)) := by
  obtain ⟨k,b,r⟩ := (a.add n).fits
  let t := fun x i => walk (label x) (cursor (f x) (g x)) i
  have c : Calc E (fun x => packet (t x (k₁ x))) := by
    refine Calc.loop (state:=fun x i => packet (t x i)) d ?_
      (packetSmall b.size d.size) (fun x _ l => walk_width (p.rise x) (r x) l) ?_
    · apply (packetView (τ:=fun x => t x 0)).mpr
      exact ⟨⟨.const true,a,n⟩,Roster.nil _ _⟩
    intro Y G i j e _ _ s
    have q := (packetView (τ:=fun y => t (i y) (j y))).mp s
    exact move_fast (τ:=fun y => t (i y) (j y)) s ((p.lift e).seek q.1.first q.1.count
      (fun y => Nat.le_trans (walk_bound (p.rise (i y)) (f (i y)) (g (i y)) (j y)).1 (v (i y))))
  exact ((packetView (τ:=fun x => t x (k₁ x))).mp c).2.eq
    (fun x => walk_read (p.rise x) _ _ _)

theorem runMaxNum (b : Num E f) : Num E (fun x => Cost.runMax (f x)) :=
  ((((Num.const 2).mul b).add (.const 6)).add
    (b.mul ((Num.const 14).mul (((Num.const 4).mul b).add (.const 14))))).add (.const 12)

theorem Site.runs (p : Site E I) (b : Calc E u) (h : ∀ x, readBits3 (u x)=some (I x)) :
    Roster E (fun _ => runWord) (fun x => (extract (I x)).runs (H (I x))) := by
  apply (p.labels.partition (.const 0) p.height (runMaxNum b.length) (by simp)).eq
  intro x
  have rise := p.labels.rise x
  have a := (extract (I x)).score_bound (H (I x))
  apply Cost.stable rise (by rw [Nat.zero_add];omega)
  rw [(Front.size (p.ok x)).2]
  exact Cost.cap_le (h x) (p.ok x)

theorem runs_fit (I : Instance) :
    Within (H I) ((extract I).runs (H I)) := by
  have t := (partition_bound (p:=(extract I).score) (fun _ _ h => ((extract I).order h).1)
    0 (H I) ((extract I).runBound (H I))).2
  rwa [Nat.zero_add] at t

theorem coarsest_height (g : Input) (L : List Run) :
    coarsest 0 (L.map (fun z => (g.levelsAt z.start z.seams).length))=g.height L := by
  induction L <;> simp [coarsest,Input.height, *]

theorem Site.depth (p : Site E I) (w : Roster E (fun _ => runWord)
    (fun x => (extract (I x)).runs (H (I x)))) : Num E (fun x => Cost.depth (I x)) := by
  let T := fun x (z : Run) => ((extract (I x)).levelsAt z.start z.seams).length
  have b : LevelsList E (fun x => ((extract (I x)).runs (H (I x))).map (T x)) := by
    apply w.map (D:=fun _ => unary) (T:=T)
    intro Y G r z e m u
    have h := (readRun (l:=z)).mp u
    exact ((p.lift e).levels h.first h.count
      (fun y => Nat.le_trans (Cost.contained _ _ (m y)) (Nat.le_max_right ..))).view.length
  exact (b.max (.const 0)).eq (fun _ => coarsest_height ..)

theorem Site.parts (p : Site E I) (a : Binary E f) (n : Binary E g)
    (t : Num E h) (v : ∀ x, f x+g x≤H (I x)) :
    Roster E (fun _ => runWord) (fun x =>
      partitionBy ((extract (I x)).lattice (f x) (h x)) 35 (f x) (g x)) :=
  (p.grid a t (by intro x;have := v x;omega)).partition a n (.const 35) v

end Rail
end Uniform
