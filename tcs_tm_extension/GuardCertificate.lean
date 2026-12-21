import GuardPartition

namespace Wiring.Phase.Guards.Input
open Rank DAG
variable {g : Input} {a n d : Nat}

def runs (g : Input) (n : Nat) := partitionBy g.score (g.runBound n) 0 n

def height (g : Input) : List Run → Nat
  | [] => 0
  | r::rs => max (g.levelsAt r.start r.seams).length (g.height rs)

theorem height_iff (g : Input) (R : List Run) (d : Nat) :
    g.height R ≤ d ↔ ∀ r ∈ R, (g.levelsAt r.start r.seams).length ≤ d := by
  induction R with
  | nil => simp [height]
  | cons r rs ih => simp [height,Nat.max_le,ih]

def D (g : Input) (n : Nat) := g.height (g.runs n)
def split (g : Input) (n : Nat) := g.blocks (g.runs n)

/-- No SplitAt, periodicity, lattice, or descent hypothesis. The
list of seams is the semantic trace, not a required input table. -/
theorem certificate (g : Input) (n : Nat) :
    (g.split n).length ≤ g.runBound n ∧ stitch (g.split n) = g.word 0 n ∧
    SplitAt (Levels (steps n) (g.D n)) (g.split n) := by
  have h := g.score_bound n
  obtain ⟨len,eq,rs⟩ := g.partition_ok g.score (fun _ _ l => (g.order l).1) (g.runBound n) 0 n (by rw [Nat.zero_add]; omega)
  refine ⟨by simpa [split,blocks,runs],eq,?_⟩
  intro q hq
  obtain ⟨r,m,rfl⟩ := List.mem_map.mp hq
  obtain ⟨_,le,same⟩ := rs r m
  have cap : (g.levelsAt r.start r.seams).length ≤ g.D n :=
    ((g.height_iff (g.runs n) _).mp (Nat.le_refl _)) r m
  refine ⟨certified (clean_of_equal same) (active_levels g _ _).2.2 cap
    (Nat.lt_of_le_of_lt (by omega) (Nat.lt_log2_self (n:=n))),?_⟩
  cases r.next <;> simp

theorem compress_input (g : Input) (n : Nat) :
    Fits (g.word 0 n)
      (min (2*n) ((g.runs n).length*(2*(2*(steps n)+281)*70^(g.D n)+4))) := by
  obtain ⟨_,eq,ok⟩ := g.certificate n
  have v := compress ok
  rw [eq,word_length] at v
  simpa only [split,blocks,List.length_map] using v

theorem run_input {β : Type} (g : Input) (n : Nat)
    (value : List g.Table → β) (op : β → β → β)
    (append : ∀ s t, value (s++t) = op (value s) (value t)) :
    ∃ P : Plan g.Table, P.trace = g.word 0 n ∧
      P.cost ≤ min (2*n) ((g.runs n).length*(2*(2*(steps n)+281)*70^(g.D n)+4)) ∧
      P.run (value []) (fun a => value [a]) op = value (g.word 0 n) := by
  obtain ⟨P,eq,h⟩ := g.compress_input n
  exact ⟨P,eq,h,by rw [Plan.run_ok value op append,eq]⟩

end Wiring.Phase.Guards.Input
