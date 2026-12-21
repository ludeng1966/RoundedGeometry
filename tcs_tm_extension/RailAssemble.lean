import RailRun

/-! Assemble subplans and their marked seams in the source order.
The dispatcher overhead is additive in the source job count. -/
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
open Return
namespace Engine
variable {B : X → Book} {K : Book} {p q : (x : X) → Cell (B x)}
variable {s : Book} {α β : Cell s} {a₀ e₀ d₀ t₀ : Nat} {A : List Nat}
variable {R : List Run} {pre : Word}
open DAG
variable {q₀ : Word} {P₀ P₁ : Plan (Letter s.obj)}
variable {parts : Nat → Nat → Plan (Letter s.obj)} {bill : Nat → Nat → Nat}

def Program (s : Book) (σ : Bool) (pre : Word) (part : Nat → Nat → Plan (Letter s.obj))
    (bill : Nat → Nat → Nat) := Thin s pre ∧ ∀ a n, a+n≤H s.obj →
      Emit s σ (callOn pre a n) (part a n) (4*bill a n)

theorem direct (s : Book) (σ : Bool) : Program s σ scan (extract s.obj).raw scanJobs :=
  ⟨scanThin s,sweep_part s σ⟩

def markedLeaf (s : Book) (z : Run) : Plan (Letter s.obj) :=
  if z.next then .seam ((extract s.obj).seam (z.start+z.seams)) else .empty

theorem combine_group {z : Run} (h : Inside (H s.obj) z) (p q : Plan (Letter s.obj)) :
    Emit s σ (merge (junction z) z.next (data s (value s σ p)) ++ data s (value s σ q))
      (.join p (.join (markedLeaf s z) q)) 1 := by
  have t : junction z < lengthY s.obj := by
    rcases z with ⟨a,n,b⟩
    unfold Inside at h
    cases b <;> simp [junction,lengthY] at h ⊢ <;> omega
  have u := Eval.leaf (join_width t z.next (compact s σ p) (compact s σ q))
    (merge_ok σ s (junction z) t z.next _ _)
  unfold Emit
  rcases z with ⟨a,n,b⟩
  cases b <;> exact u

theorem Program.grouped (p : Program s σ pre parts bill) (v : Few s R) :
    Emit s σ (group pre R) ((extract s.obj).assemble parts R) (4*assembleJobs bill R+1) := by
  induction R with
  | nil =>
    exact Eval.leaf (p.1.batch v) (group_ok σ s.word pre [])
  | cons z R ih =>
    have b := v.2 z (by simp)
    have m := p.2 z.start z.seams (by unfold Inside at b;omega)
    have a := compact s σ (parts z.start z.seams)
    have l := ih v.tail
    have j := combine_group (σ:=σ) b (parts z.start z.seams) ((extract s.obj).assemble parts R)
    have w := Eval.call (after_width p.1 v a)
      (first_ok σ s.word z (group pre R) _) l j
    exact (Eval.call (p.1.batch v) (group_ok σ s.word pre (z::R)) m w).more
      (by rw [assembleJobs];omega)

theorem splitFew (s : Book) (t a n : Nat) (b : a+n≤H s.obj) :
    Few s (partitionBy ((extract s.obj).lattice a t) 35 a n) := by
  obtain ⟨m,h⟩ := partition_bound (lattice_rise (extract s.obj) a t) a n 35
  refine ⟨Nat.le_trans m (Nat.le_add_left ..),fun z l => ?_⟩
  exact Nat.le_trans (h z l) b

theorem Program.grid (p : Program s σ pre parts bill) (v : Thin s (splitAt t₀ pre)) :
    Program s σ (splitAt t₀ pre) ((extract s.obj).subdivide t₀ parts)
      ((extract s.obj).splitJobs t₀ bill) := by
  refine ⟨v,fun a n b => ?_⟩
  have j := p.grouped (splitFew s t₀ a n b)
  have e := Emit.relay (v.fits (Nat.le_trans b (Nat.le_max_right ..)))
    (grid_ok σ s t₀ pre a n b) j
  exact e.longer (by unfold splitJobs;omega)

end Engine
end Rail
end Uniform
