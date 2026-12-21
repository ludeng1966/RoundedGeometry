import PhaseDecoded

/-! On a syntactically decoded two-gate row it suffices to check
three signed inequalities per interval. There is no generator promise. -/
open Unified
namespace Wiring.Phase.Guards.Front.Cost
open Unified.Rails.Endpoint Unified.Rails.Endpoint.Upper
open Wiring.Phase.Slices
variable {I : Instance} {s : Bits.Stream} {n : Nat} {σ : Bool} {F : Rank.Format}
variable {w : Nat} {r x y : Int} {c : Rule} {j k : Nat}
open Serial
variable {r1 r2 : Int} {u : Record4} {v : List (Unified.Gate 3)}

def intervalCells (w : Nat) (F : Rank.Format) (x y : Int) :=
  let a := before w x (-Unified.limit F)
  let b := before w y x
  let c := before w (Unified.limit F) y
  (!(a.1 || b.1 || c.1),a.2+b.2+c.2+3)

def intervalMax (w : Nat) := 3*(w+2)+3

theorem interval_ok (l : Room n w) (p : formatCharge F ≤ n)
    (a : x.natAbs < 2^n) (b : y.natAbs < 2^n) :
    ((intervalCells w F x y).1 ↔ Frame.FiniteRank F x ∧ x≤y ∧ Frame.FiniteRank F y) ∧
    (intervalCells w F x y).2 ≤ intervalMax w := by
  have z := rank_limit p
  have v : n ≤ w := by unfold Room at l;omega
  have k : (Unified.limit F).natAbs < 2^w := by
    unfold Unified.limit; rw [Int.natAbs_natCast]; exact Serial.lift z v
  have f := before_ok (Serial.lift a v) (y:=-Unified.limit F) (by rw [Int.natAbs_neg];exact k)
  have g := before_ok (Serial.lift b v) (Serial.lift a v)
  have h := before_ok k (Serial.lift b v)
  simp only [intervalCells,f.1,g.1,h.1,intervalMax]
  refine ⟨?_,by omega⟩
  simp only [Bool.not_eq_true',Bool.or_eq_false_iff,decide_eq_false_iff_not]
  unfold Frame.FiniteRank Unified.limit
  omega

def rowCells (w : Nat) (F : Rank.Format) : List (Unified.Gate 3) → Bool × Nat
  | [x,y] =>
    let a := intervalCells w F x.lo x.hi
    let b := intervalCells w F y.lo y.hi
    (a.1 && b.1,a.2+b.2+1)
  | _ => (false,1)

def rowMax (w : Nat) := 2*intervalMax w+1

theorem row_ok (l : Room n w) (p : formatCharge F ≤ n)
    (k : v = readRow F u) (m : Short n u) :
    (rowCells w F v).1 = Classify.rowOK F v ∧ (rowCells w F v).2 ≤ rowMax w := by
  have a := interval_ok l p m.1 m.2.1
  have b := interval_ok l p m.2.2.1 m.2.2.2
  subst v
  refine ⟨?_,?_⟩
  · apply Bool.eq_iff_iff.mpr
    simp only [Classify.row_iff,readRow,rowCells,Bool.and_eq_true,a.1,b.1]
    simp [GuardAt,and_assoc]
  simp only [readRow,rowCells,rowMax]
  omega

def allRows (w : Nat) (I : Instance) :=
  let g := scan (rowCells w (fmt I)) I.body.words
  (g.1.all id,g.2+2*I.body.words.length+1)

theorem all_rows (h : readBits3 s = some I) (l : Room s.length w) :
    (allRows w I).1 = I.body.words.all (Classify.rowOK (fmt I)) ∧
    (allRows w I).2 ≤ s.length*rowMax w+2*s.length+1 := by
  have p : formatCharge (fmt I) ≤ s.length := read_charge h 0
  have u (v) (m : v ∈ I.body.words) : (rowCells w (fmt I) v).1 = Classify.rowOK (fmt I) v ∧
      (rowCells w (fmt I) v).2 ≤ rowMax w := by
    obtain ⟨_,e,d⟩ := (decoded_form h).2 _ m
    exact row_ok l p e d
  have e : I.body.words.map (fun v => (rowCells w (fmt I) v).1) =
      I.body.words.map (Classify.rowOK (fmt I)) := List.map_congr_left fun _ m => (u _ m).1
  have v := rows_le h
  have z := Nat.le_trans (Input.sum_le (f:=fun v => (rowCells w (fmt I) v).2) (L:=I.body.words)
    (fun _ m => (u _ m).2)) (Nat.mul_le_mul_right _ (Nat.le_of_lt v))
  simp only [allRows,scan_spec,e]
  exact ⟨by simp,by omega⟩

end Wiring.Phase.Guards.Front.Cost
