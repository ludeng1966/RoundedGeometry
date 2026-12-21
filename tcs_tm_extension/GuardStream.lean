import GuardInput
import GuardPlanner

/-! Public phase entry point. 'length' in this file counts seams,
so the single-slice case has zero seams. One initial slice summary is
external to the plan. -/
namespace Wiring.Phase.Guards.Front
open Unified.Rails.Endpoint DAG
variable {I : Instance} {s : Bits.Stream}

abbrev Compiled := (I : Instance) × Plan (extract I).Table

def compileStream (s : Bits.Stream) : Option Compiled := do
  let I ← readBits3 s
  if Classify.legal I then some ⟨I,(extract I).build (H I)⟩ else none

theorem accepted (s : Bits.Stream) :
    (compileStream s).isSome = true ↔ ∃ I, readBits3 s = some I ∧ I.Legal := by
  cases d : readBits3 s with
  | none => simp [compileStream,d]
  | some I =>
    cases e : Classify.legal I <;> simp [compileStream,d,e,← Classify.legal_iff]

theorem guard_plan (decoded : readBits3 s = some I) (ok : I.Legal) :
    let g := extract I
    let n := H I
    ∃ P : Plan g.Table, compileStream s = some ⟨I,P⟩ ∧
      P.trace = g.word 0 n ∧ (g.runs n).length ≤ cap I ∧
      P.cost ≤ min (2*n) ((g.runs n).length*(2*(2*steps n+281)*70^(g.D n)+4)) ∧
      ∀ {β : Type} (value : List g.Table → β) (op : β → β → β),
        (∀ u v, value (u++v) = op (value u) (value v)) →
        P.run (value []) (fun t => value [t]) op = value (g.word 0 n) := by
  have h := (extract I).build_ok (H I)
  exact ⟨(extract I).build (H I),by simp [compileStream,decoded,Classify.legal_iff,ok],
    h.1,(guard_certificate decoded ok).2.1,h.2,fun value op => (extract I).run_build _ value op⟩

/-- Number of primitive wall comparisons in one pass over the cuts.
A score evaluation uses one current and one initial pass. -/
def charges (g : Input) (j : Nat) :=
  Input.sum g.rules (fun c => (locate g.fmt c (g.Y j)).2)

def passBound (I : Instance) := I.body.words.length *
  (2*steps (box I 1).len + 2*steps (box I 2).len)

theorem charges_le (ok : I.Legal) (j : Nat) : charges (extract I) j ≤ passBound I := by
  have r (L : List (List (Unified.Gate 3))) (m : ∀ w ∈ L, w ∈ I.body.words) :
      Input.sum (L.flatMap (rows I)) (fun c => steps c.axis.len) =
        L.length * (2*steps (box I 1).len + 2*steps (box I 2).len) := by
    induction L with
    | nil => simp [Input.sum]
    | cons w ws ih =>
      obtain ⟨u,v,rfl,_⟩ := (legal_parts ok).2.1 w (m w (by simp))
      have t := ih (fun x p => m x (by simp [p]))
      unfold Input.sum at t ⊢
      simp only [List.flatMap_cons,rows,List.cons_append,List.nil_append,List.length_cons,
        List.map_cons,List.sum_cons,lo,hi,Nat.succ_mul ws.length]
      omega
  unfold charges passBound
  rw [← r I.body.words (fun _ h => h)]
  exact (Input.sum_order _ _ _ (fun c _ => (locate_ok _ _ _).1)).1

/-- Outer label bisection uses at most steps n midpoint evaluations,
plus one start score. Each evaluation makes two passes over the list.
We do not charge the format arithmetic or individual tape accesses. -/
theorem nested_bound (ok : I.Legal) (a n : Nat) :
    let g := extract I
    let probes := (Input.seekBy g.score a n).2
    probes ≤ steps n ∧
    ∀ visit : Nat → Nat, Input.sum (List.range (probes+1))
      (fun i => charges g 0 + charges g (visit i)) ≤ (steps n+1)*(2*passBound I) := by
  let g := extract I
  have bound := (Input.seek_ok g.score (fun _ _ l => (g.order l).1) a n).2.1
  refine ⟨bound,?_⟩
  intro visit
  have cost (i : Nat) : charges g 0 + charges g (visit i) ≤ 2*passBound I := by
    have := charges_le ok 0; have := charges_le ok (visit i)
    unfold g; omega
  have total (m : Nat) : Input.sum (List.range m) (fun i => charges g 0 + charges g (visit i)) ≤
      m * (2*passBound I) := by
    induction m with
    | zero => simp [Input.sum]
    | succ m ih =>
      unfold Input.sum at *
      rw [List.range_succ,List.map_append,List.sum_append,Nat.succ_mul]
      simpa using Nat.add_le_add ih (cost m)
  exact Nat.le_trans (total _) (Nat.mul_le_mul_right _ (Nat.succ_le_succ bound))

end Wiring.Phase.Guards.Front
