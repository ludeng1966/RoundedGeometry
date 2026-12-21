import PhaseCutSearch

/-! Combine the individual serial charges along the list actually
queried. Charges depend on the measured inner bisection lengths. -/
open Unified
namespace Wiring.Phase.Guards.Front.Cost
open Unified.Rails.Endpoint Unified.Rails.Endpoint.Upper
open Wiring.Phase.Slices
variable {I : Instance} {s : Bits.Stream} {n : Nat} {σ : Bool} {F : Rank.Format}
variable {w : Nat} {r x y : Int} {c : Rule} {j k : Nat}
open Serial
open Input

theorem sum_fee {X : Type} {L : List X} {f a : X → Nat} {b d : Nat}
    (h : ∀ x ∈ L, f x ≤ b + a x*d) :
    Input.sum L f ≤ L.length*b + Input.sum L a*d := by
  induction L with
  | nil => simp [Input.sum]
  | cons x xs ih =>
    have g := ih (fun y m => h _ (List.mem_cons_of_mem _ m))
    have u := h x (by simp)
    simp only [Input.sum,List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul xs.length,
      Nat.add_mul] at g ⊢
    omega

def cutPass (w : Nat) (g : Input) (j : Nat) :=
  (g.rules.map fun c => (rankCells w g c j).1,
    Input.sum g.rules fun c => (rankCells w g c j).2)

theorem pass_correct (h : readBits3 s = some I) (ok : I.Legal) (l : Large s.length w)
    (u : j ≤ lengthY I) :
    let g := extract I
    (cutPass w g j).1 = g.rules.map (fun c => g.pos c j) ∧
    (cutPass w g j).2 ≤ g.rules.length*rankPrice w + charges g j*locatePrice w := by
  refine ⟨List.map_congr_left (fun _ m => (rank_cells h ok l m u).1),
    sum_fee (fun _ m => (rank_cells h ok l m u).2)⟩

def passMax (n w : Nat) := (4*n)*rankPrice w + thresholdMax n*locatePrice w

theorem pass_bound (h : readBits3 s = some I) (ok : I.Legal) (l : Large s.length w)
    (u : j ≤ lengthY I) :
    (cutPass w (extract I) j).2 ≤ passMax s.length w := by
  apply Nat.le_trans (pass_correct h ok l u).2
  rw [(size ok).1]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_of_lt (rows_le h))))
    (Nat.mul_le_mul_right _ (Nat.le_trans (charges_le ok _) (passes h ok).2))

def initialCuts (w : Nat) (I : Instance) :=
  Input.sum (requests I) fun j => (cutPass w (extract I) 0).2 + (cutPass w (extract I) j).2

def queryMax (n : Nat) := runMax n*(n+2)

def initialMax (n w : Nat) :=
  queryMax n*(2*(4*n*rankPrice w)) + partitionMax n*locatePrice w

theorem query_bound (h : readBits3 s = some I) (ok : I.Legal) :
    (requests I).length ≤ queryMax s.length :=
  Nat.le_trans (request_bound h ok).1
    (Nat.mul_le_mul_right _ (Nat.le_trans (guard_certificate h ok).2.1 (cap_le h ok)))

theorem initial_bound (h : readBits3 s = some I) (ok : I.Legal) (l : Large s.length w) :
    initialCuts w I ≤ initialMax s.length w := by
  apply Nat.le_trans _ (Nat.add_le_add
    (Nat.mul_le_mul_right (2*(4*s.length*rankPrice w)) (query_bound h ok))
    (Nat.mul_le_mul_right (locatePrice w) (partition_bound h ok)))
  apply sum_fee
  intro j m
  have a := (pass_correct h ok l (j:=0) (Nat.zero_le _)).2
  have b := (pass_correct h ok l (j:=j)
    (Nat.le_trans ((request_bound h ok).2 _ m) (Nat.le_max_right ..))).2
  have d := Nat.mul_le_mul_right (rankPrice w) (Nat.mul_le_mul_left 4 (Nat.le_of_lt (rows_le h)))
  rw [(size ok).1] at a b
  rw [Nat.add_mul (charges ..)]
  omega

end Wiring.Phase.Guards.Front.Cost
