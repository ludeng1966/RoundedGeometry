import RoundedGuards

/-! Run from either extracted project with
    lake env lean ../PaperExamples.lean
No VM or native decision oracle is used for the equality proofs. -/
open Lean.Grind Std RN Wiring.Rows
namespace PaperExamples

/-- Clause 0 is (x₁ ∨ x₂ ∨ x₃). Clause 1 is (±x₁ ∨ x₂ ∨ x₄). -/
def exampleAB (sign : Bool) : CNF where
  r := 4
  m := 2
  lit c i := if i=0 then ⟨0, if c=0 then true else sign⟩
    else if i=1 then ⟨1,true⟩ else ⟨if c=0 then 2 else 3,true⟩
  vars := by decide
  nonempty := by decide
  bound := by
    intro c _ i _
    by_cases a : i=0 <;> by_cases b : i=1 <;> by_cases d : c=0 <;> simp [a,b,d]

def serial (sign : Bool) (b : Nat) (h : b ≤ 2) :=
  (exampleAB sign).serial b h 18 (by change 4+10 ≤ 18; decide) (by change 128*(6*2) ≤ 2^18; decide)

theorem truth_table :
    (exampleAB true).K = 13 ∧ (exampleAB false).K = 12 ∧
    (exampleAB true).offset = 4 ∧ (exampleAB false).offset = 4 := by
  decide +kernel

variable {F : Type} [LE F] [LT F] [IsLinearOrder F] [LawfulOrderLT F] [Field F] [OrderedRing F]

theorem opening (complete : CompleteD F) (σ sign : Bool) :
    Answer F (serial sign 0 (by decide)) σ 20 ∧
    Answer F (serial sign 1 (by decide)) σ 5 ∧
    Answer F (serial sign 2 (by decide)) σ (if sign then 2 else 1) := by
  have h := truth_table
  simp only [answer_iff complete,serial,CNF.counts]
  cases sign <;> simp [h.1,h.2.1,h.2.2.1,h.2.2.2,CNF.num,show ∀ s, (exampleAB s).r = 4 from fun _ => rfl]

/-- A repeated literal constrains just one variable. The second row is
either the same unit clause, a contradiction, or a tautology. -/
def pair (s t : Bool) : CNF where
  r := 1
  m := 2
  lit c i := ⟨0,if c=0 then true else if i=0 then s else t⟩
  vars := by decide
  nonempty := by decide
  bound := by intros; exact Nat.le_refl 1

theorem zero_one :
    (pair false false).K = 0 ∧ (pair true true).K = 1 ∧
    (pair false true).K = 1 ∧ (pair false true).offset = 1 ∧
    (pair false false).recover (formulaCount (pair false false).query) = 0 ∧
    (pair true true).recover (formulaCount (pair true true).query) = 1 := by
  decide +kernel

def repeated : Mono where
  r := 2
  m := 2
  x _ := 0
  y c := if c=0 then 1 else 0
  vars := by decide
  nonempty := by decide
  bound := by intro c _; split <;> decide

theorem parallel (complete : CompleteD F) (σ : Bool) :
    Answer F repeated.rows σ 7 ∧ repeated.K = 2 ∧ repeated.offset = 5 := by
  rw [answer_iff complete,Mono.counts]
  decide +kernel

theorem path_counts :
    Branch.ways (Branch.models (exampleAB true)) = 13 ∧
    Branch.ways (Branch.misses (exampleAB true)) = 4 ∧
    Branch.ways (Branch.models (exampleAB false)) = 12 ∧
    Branch.ways (Branch.misses (exampleAB false)) = 4 ∧
    Branch.ways (Branch.parallel repeated.rows) = 7 := by
  decide +kernel

theorem leaf_templates (complete : CompleteD F) (σ : Bool) (j : Nat) (a : j < 8) :
    let f := Template.frame 3 (by decide)
    let M := fun k => k = liveK j - 1 ∨ k = liveK j
    (Template.guards f).length = 6 ∧
      ∀ i, i < 3 → (Template.exposed F f M σ i ↔ gray j i = false) := by
  refine ⟨Template.guards_count _,fun i h =>
    Template.exposed_iff complete (f:=Template.frame 3 (by decide))
      (M:=fun k => k = liveK j - 1 ∨ k = liveK j) (j:=j) a h (.inr rfl) ?_ σ⟩
  intro k v
  unfold Wiring.Next; omega

open Wiring.Phase.DAG in
theorem schedule :
    expand [true,false] (binary 4 13) = copies [true,false] 13 ∧
    rounds (binary 4 13) ≤ 8 := binary_ok (k:=4) (n:=13) (by decide) _

end PaperExamples
#print axioms PaperExamples.truth_table
#print axioms PaperExamples.opening
#print axioms PaperExamples.zero_one
#print axioms PaperExamples.parallel
#print axioms PaperExamples.path_counts
#print axioms PaperExamples.leaf_templates
#print axioms PaperExamples.schedule
