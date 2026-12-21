import PhaseGridCells

/-! Letters witness periodicity in the proof. Offsets suffice during
evaluation, so the compiler outputs unit leaves, without producing
closures for any seam comparison table. -/
open Unified
namespace Wiring.Phase.Guards.Front.Cost
open Unified.Rails.Endpoint Unified.Rails.Endpoint.Upper
open Wiring.Phase.Slices
variable {I : Instance} {s : Bits.Stream} {n : Nat} {σ : Bool} {F : Rank.Format}
open DAG Input
variable {α : Type} {g : Input} {c N w : Nat}

def skeleton : Plan α → Plan Unit
  | .empty => .empty
  | .seam _ => .seam ()
  | .join p q => .join (skeleton p) (skeleton q)
  | .share p s => .share (skeleton p) s

theorem skeletal_cost (P : Plan α) : (skeleton P).cost = P.cost := by
  induction P <;> simp_all only [skeleton,Plan.cost]

theorem skeleton_run {R : Type} [DecidableEq R] (rows : List R) (w : Nat)
    (f : Nat → Stack.Packet R) (a : Nat) (P : Plan α) :
    Stack.tour rows w f a (skeleton P) = Stack.tour rows w f a P := by
  induction P generalizing a with
  | empty => rfl
  | seam => rfl
  | join _ _ ih jh => simp only [skeleton,Stack.tour,ih,jh]
  | share _ _ ih => simp only [skeleton,Stack.tour,ih]

abbrev Labor := Plan Unit × Nat
abbrev Builder := Nat → Nat → Labor

def Charges (g : Input) (N c : Nat) (f : Builder) (expected : Nat → Nat → Plan g.Table)
    (jobs : Nat → Nat → Nat) :=
  ∀ a m, a+m ≤ N → (f a m).1 = skeleton (expected a m) ∧ (f a m).2 ≤ jobs a m*c

def sweepPlan : Nat → Labor
  | 0 => (.empty,1)
  | n+1 =>
    let t := sweepPlan n
    (.join (.seam ()) t.1,t.2+1)

theorem sweep_plan (L : List α) : sweepPlan L.length = (skeleton (Plan.direct L),L.length+1) := by
  induction L with
  | nil => rfl
  | cons a L ih => simp only [List.length_cons,sweepPlan,ih,Plan.direct,skeleton]

def sweepBuild : Builder := fun _ => sweepPlan

theorem sweep_build (g : Input) (N : Nat) (v : 1 ≤ c) :
    Charges g N c sweepBuild g.raw scanJobs := by
  intro a m _
  have z := sweep_plan (g.word a m)
  rw [word_length] at z
  simp only [sweepBuild,z,scanJobs,raw]
  exact ⟨trivial,Nat.le_mul_of_pos_right _ v⟩

def batch (f : Builder) : List Run → Labor
  | [] => (.empty,0)
  | r::rs =>
    let t := batch f rs
    let k : Plan Unit := if r.next then .seam () else .empty
    let l := f r.start r.seams
    (.join l.1 (.join k t.1), l.2+t.2+3)

theorem batch_ok {f : Builder} {part : Nat → Nat → Plan g.Table} {t : Nat → Nat → Nat}
    (h : Charges g N c f part t) (v : 2 ≤ c) (R : List Run)
    (sz : ∀ r ∈ R, r.start+r.seams ≤ N) :
    (batch f R).1 = skeleton (g.assemble part R) ∧
      (batch f R).2 ≤ assembleJobs t R*c := by
  induction R with
  | nil => simp [batch,assemble,skeleton,assembleJobs]
  | cons r rs ih =>
    have a := h r.start r.seams (sz r (by simp))
    have b := ih (fun x m => sz x (List.mem_cons_of_mem _ m))
    simp only [batch,a.1,b.1,assemble,skeleton,assembleJobs,Nat.add_mul]
    exact ⟨by cases r.next <;> simp [skeleton],by omega⟩

end Wiring.Phase.Guards.Front.Cost
