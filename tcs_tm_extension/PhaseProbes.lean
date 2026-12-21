import PhaseRows

/-! The full interior star is tested before attaching a probe. On the
original track its unique tie-owning rank tuple is tested. Sampling
an empty star because of a failed strict clip test gives rejection. -/
open Lean.Grind Std RN open Unified
namespace Wiring.Phase.Guards.Front.Cost
open Unified.Rails.Endpoint Unified.Rails.Endpoint.Upper
open Wiring.Phase.Slices
variable {I : Instance} {s : Bits.Stream} {n : Nat} {σ : Bool} {F : Rank.Format}
variable {w j : Nat} {b : Bool} {v : VecD Int 3}

def scan {X Y : Type} (f : X → Y × Nat) : List X → List Y × Nat
  | [] => ([],0)
  | x::xs =>
    let a := f x
    let b := scan f xs
    (a.1::b.1,a.2+b.2)

theorem scan_spec {X Y : Type} (f : X → Y × Nat) (xs : List X) :
    scan f xs = (xs.map fun x => (f x).1,Input.sum xs fun x => (f x).2) := by
  induction xs <;> simp_all [scan,Input.sum]

def modelCells (w : Nat) (ok : I.Legal) (v : VecD Int 3) :=
  let j := anchorOf I v
  let R := scan (fun i => timedBox w ok (j,i)) (rowList I)
  (R.1.any (fun B => (List.finRange 3).all fun t => (B t).has (v t)),R.2)

theorem model_cells (h : readBits3 s = some I) (ok : I.Legal) (l : Large s.length w)
    (m : v ∈ samples I σ b) :
    (modelCells w ok v).1 = model I v ∧
    (modelCells w ok v).2 ≤ s.length*boxMax s.length w := by
  have u := anchorOf_ok ok m
  have a := Nat.le_trans u.1 (show H I ≤ lengthY I from Nat.le_max_right ..)
  simp only [modelCells,scan_spec]
  refine ⟨?_,row_bound h ok l a⟩
  have e (r : Row I) := (timed_box h ok l (a:=(anchorOf I v,r)) a).1
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_map,List.any_eq_true,rowList,List.mem_finRange,true_and,true_implies,
    Function.comp_apply,List.all_eq_true,e,Seg.has,Bool.and_eq_true,decide_eq_true_eq]
  rw [model,List.any_eq_true]
  apply exists_congr
  intro i
  change inBrick (brick I (anchorOf I v,i)) v ↔ _
  rw [brick_iff]
  simp only [u.2,List.mem_finRange,gateTest,Bool.and_eq_true,decide_eq_true_eq,true_and]
  rfl

def pinCells (w : Nat) (ok : I.Legal) (σ b : Bool) :=
  let z := scan (modelCells w ok) (samples I σ b)
  ((!σ || strictPin I b) && z.1.all id,z.2)

theorem pin_cells (h : readBits3 s = some I) (ok : I.Legal) (l : Large s.length w) (σ b : Bool) :
    (pinCells w ok σ b).1 = pinOK I σ b ∧
    (pinCells w ok σ b).2 ≤ 8*(s.length*boxMax s.length w) := by
  simp only [pinCells,scan_spec]
  have e : (samples I σ b).map (fun v => (modelCells w ok v).1) =
      (samples I σ b).map (model I) :=
    List.map_congr_left (fun _ m => (model_cells h ok l m).1)
  refine ⟨?_,Nat.le_trans (Input.sum_le (fun _ m => (model_cells h ok l m).2))
    (Nat.mul_le_mul_right _ (samples_size ..))⟩
  rw [e]
  cases σ
  · simp [samples,pinOK]
  change _ = (strictPin I b && (star I b).all (model I))
  cases u : strictPin I b <;> simp [samples,u]

end Wiring.Phase.Guards.Front.Cost
