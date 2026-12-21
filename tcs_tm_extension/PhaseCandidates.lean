import PhaseInitial

/-! Compute each rule's possible moving exponent by inspecting the
two endpoints. Erasing duplicates is a bounded list scan. -/
open Unified
namespace Wiring.Phase.Guards.Front.Cost
open Unified.Rails.Endpoint Unified.Rails.Endpoint.Upper
open Wiring.Phase.Slices
variable {I : Instance} {s : Bits.Stream} {n : Nat} {σ : Bool} {F : Rank.Format}
variable {w : Nat} {r x y : Int} {c : Rule} {j k : Nat}
open Serial
open Input
variable {a m e : Nat}

def candidate (w : Nat) (g : Input) (a j e : Nat) (c : Rule) :=
  let l := rankCells w g c a
  let r := rankCells w g c j
  let t := blockCells w g.fmt r.1
  let u := before w r.1 l.1
  let v := minus w e t.1.2 0
  (if u.1 && decide (v.1.2≠0) then some t.1.2 else none,l.2+r.2+t.2+u.2+v.2+1)

def candidateMax (n w : Nat) := 2*oneRank n w + blockMax w + 2*w+4

theorem candidate_ok (h : readBits3 s = some I) (ok : I.Legal) (l : Room s.length w)
    (u : a ≤ j) (f : j ≤ H I) (d : e ≤ s.length+1)
    (c : Rule) (m : c ∈ (extract I).rules) :
    let g := extract I
    (candidate w g a j e c).1 =
      (if g.pos c a ≠ g.pos c j ∧ e < g.scale c j then some (g.scale c j) else none) ∧
    (candidate w g a j e c).2 ≤ candidateMax s.length w := by
  have p : formatCharge (fmt I) ≤ s.length := read_charge h 0
  have y := Nat.le_trans f (show H I ≤ lengthY I from Nat.le_max_right ..)
  have r := one_rank h ok l.large ⟨c,m⟩ y
  have z := one_rank h ok l.large ⟨c,m⟩ (Nat.le_trans u y)
  dsimp only at z r
  let g := extract I
  have v (i) : (g.pos c i).natAbs ≤ Rank.K g.fmt+1 ∧ g.scale c i ≤ s.length+1 :=
    (locate_width p (rule_ok ok m) (g.Y i)).2.2
  have k := block_cells p l (v j).1
  have t := small w
  have rr : Rank.K g.fmt < 2^s.length := rank_limit p
  have := v j; have := v a
  unfold Room at l
  have x := before_ok (x:=g.pos c j) (y:=g.pos c a)
    (Serial.fits (n:=s.length) (by omega) (by omega : s.length<w))
    (Serial.fits (n:=s.length) (by omega) (by omega))
  have b := borrow (show e < 2^w by omega) (show g.scale c j < 2^w by omega)
  have i := g.falling (c:=c) u
  change (blockCells w g.fmt (g.pos c j)).1 = (band g.fmt (g.pos c j),g.scale c j) ∧
    (blockCells w g.fmt (g.pos c j)).2 ≤ blockMax w at k
  unfold g at *
  simp only [candidate,z.1,r.1,k.1,x.1,b.2.2,Bool.and_eq_true,decide_eq_true_eq,candidateMax]
  refine ⟨?_,by omega⟩
  have eq : (extract I).pos c j < (extract I).pos c a ∧
      (minus w e ((extract I).scale c j) 0).1.2 ≠ 0 ↔
      (extract I).pos c a ≠ (extract I).pos c j ∧ e < (extract I).scale c j := by omega
  simp only [eq]

def uniqueCells : List Nat → List Nat × Nat
  | [] => ([],1)
  | x::xs =>
    let r := uniqueCells xs
    (if x ∈ r.1 then r.1 else x::r.1,r.2+r.1.length+2)

theorem unique_cells (xs : List Nat) (u : xs.length ≤ n) :
    (uniqueCells xs).1 = Input.distinct xs ∧ (uniqueCells xs).2 ≤ 1+xs.length*(n+2) := by
  induction xs with
  | nil => simp [uniqueCells,Input.distinct]
  | cons x xs ih =>
    rw [List.length_cons] at u
    have g := ih (by omega)
    have t := distinct_ok xs
    have b := t.1.length_le_of_subset (fun y m => (t.2 y).mp m)
    simp only [uniqueCells,g.1,Input.distinct,List.length_cons,Nat.succ_mul xs.length]
    exact ⟨trivial,by omega⟩

end Wiring.Phase.Guards.Front.Cost
