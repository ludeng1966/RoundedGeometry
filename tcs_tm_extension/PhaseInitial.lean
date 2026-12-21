import PhaseScore

/-! A w-bit all-ones countdown suffices. Only the runs actually
visited are charged. This avoids passing the geometric variation
formula as advice or computing that formula before the search. -/
open Unified
namespace Wiring.Phase.Guards.Front.Cost
open Unified.Rails.Endpoint Unified.Rails.Endpoint.Upper
open Wiring.Phase.Slices
variable {I : Instance} {s : Bits.Stream} {n : Nat} {σ : Bool} {F : Rank.Format}
open Input
variable {k a m w : Nat}

theorem stable {label : Nat → Nat} (rise : ∀ i j, i ≤ j → label i ≤ label j)
    (p : label (a+n) < label a+k) (u : k ≤ m) :
    partitionBy label m a n = partitionBy label k a n := by
  induction k generalizing m a n with
  | zero =>
    have := rise a (a+n) (by omega)
    omega
  | succ k ih =>
    cases m with
    | zero => omega
    | succ m =>
      rw [partitionBy,partitionBy]
      dsimp only
      split
      · rename_i h
        have b := (seek_ok label rise a n).2.2.2 h
        rw [ih (by rw [show a+(seekBy label a n).1+1+(n-(seekBy label a n).1-1)=a+n by omega];omega)
          (by omega)]
      rfl

def initial (w : Nat) (g : Input) (n : Nat) :=
  partitionClock w (scoreCells w g) (2^w-1) 0 n

def firstMax (n w : Nat) := 1+runMax n*partPrice w (scoreMax n w)

theorem initial_ok (h : readBits3 s = some I) (ok : I.Legal) (l : Room s.length w) :
    (initial w (extract I) (H I)).1 = (extract I).runs (H I) ∧
      (initial w (extract I) (H I)).2 ≤ firstMax s.length w := by
  let g := extract I
  have b := y_bits h ok l
  have rise := fun i j (m : i ≤ j) => (g.order m).1
  have t : g.runBound (H I) ≤ runMax s.length := by unfold g;rw [(size ok).2];exact cap_le h ok
  have e : partitionBy g.score (2^w-1) 0 (H I) = g.runs (H I) := by
    have u := g.score_bound (H I)
    have := l.run
    apply stable rise (by rw [Nat.zero_add];omega) (by omega)
  have p := partition_clock (score_clock h ok l) (by omega) (by unfold Room at l;omega)
    rise (2^w-1)
  unfold g at *
  rw [e] at p
  exact ⟨p.1,Nat.le_trans p.2 (Nat.add_le_add_left (Nat.mul_le_mul_right _ (span_bound h ok)) _)⟩

theorem contained (I : Instance) (r : Run) (m : r ∈ (extract I).runs (H I)) :
    r.start+r.seams ≤ H I := by
  let g := extract I
  have h := g.score_bound (H I)
  have t := (g.partition_ok g.score (fun _ _ l => (g.order l).1)
    (g.runBound (H I)) 0 (H I) (by rw [Nat.zero_add];omega)).2.2 r m
  rw [Nat.zero_add] at t
  exact t.2.1

end Wiring.Phase.Guards.Front.Cost
