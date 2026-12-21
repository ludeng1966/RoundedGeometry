import PhaseCandidates

/-! A clocked active-spacing pass. Both the dispatch height and each
local list are computed, without assuming or receiving a depth bound. -/
open Unified
namespace Wiring.Phase.Guards.Front.Cost
open Unified.Rails.Endpoint Unified.Rails.Endpoint.Upper
open Wiring.Phase.Slices
variable {I : Instance} {s : Bits.Stream} {n : Nat} {σ : Bool} {F : Rank.Format}
variable {w : Nat} {r x y : Int} {c : Rule} {j k : Nat}
open Serial
open Input
variable {a m : Nat} {R : List Run}

theorem options_eq {α β : Type} (L : List α) (test : α → Bool) (f : α → β) :
    (L.map fun x => if test x then some (f x) else none).filterMap id = (L.filter test).map f := by
  induction L with
  | nil => rfl
  | cons a l ih => cases u : test a <;> simp [u,ih]

def localDepth (w : Nat) (g : Input) (a m : Nat) :=
  let e := atBlock w g a
  let j := plus w a m 0
  let z := scan (candidate w g a j.1 e.1.2) g.rules
  let L := uniqueCells (z.1.filterMap id)
  ((e.1.2,L.1),e.2+j.2+z.2+L.2+z.1.length+2)

def localMax (n w : Nat) :=
  atMax w+(w+1)+4*n*candidateMax n w+(1+4*n*(4*n+2))+4*n+2

theorem local_depth (h : readBits3 s = some I) (ok : I.Legal) (l : Room s.length w)
    (u : a+m≤H I) :
    let g := extract I
    (localDepth w g a m).1 = (level g.fmt (g.anchor a),g.levelsAt a m) ∧
    (localDepth w g a m).2 ≤ localMax s.length w := by
  let g := extract I
  let e := level g.fmt (g.anchor a)
  let f := candidate w g a (a+m) e
  let t := fun c => decide (g.pos c a ≠ g.pos c (a+m) ∧ e < g.scale c (a+m))
  let R := (g.rules.filter t).map fun c => g.scale c (a+m)
  have i := at_block h ok l (j:=a) (by omega)
  have b := y_bits h ok l
  have j := plus_ok (show a<2^w by omega) (show m<2^w by omega) (Nat.zero_le 1)
  have v (c) (p : c∈g.rules) := candidate_ok h ok l (Nat.le_add_right a m) u i.2.2.2 c p
  have d : (scan f g.rules).1.length = g.rules.length := by rw [scan_spec,List.length_map]
  have x : ((scan f g.rules).1.filterMap id) = R := by
    rw [scan_spec]
    suffices z : g.rules.map (fun c => (f c).1) =
        g.rules.map (fun c => if t c then some (g.scale c (a+m)) else none) by
      simp only [z,options_eq]; rfl
    exact List.map_congr_left fun c r => by
      simp only [t,decide_eq_true_eq]; exact (v c r).1
  have t1 : g.rules.length ≤ 4*s.length := by
    unfold g; rw [(size ok).1];have := rows_le h;omega
  have y : R.length ≤ 4*s.length := by
    unfold R; rw [List.length_map];exact Nat.le_trans (List.length_filter_le ..) t1
  have q := unique_cells R y
  have z : (scan f g.rules).2 ≤ 4*s.length*candidateMax s.length w := by
    rw [scan_spec]
    exact Nat.le_trans (Input.sum_le (fun c r => (v c r).2)) (Nat.mul_le_mul_right _ t1)
  have y1 := Nat.mul_le_mul_right (4*s.length+2) y
  have q2 := Nat.le_trans q.2 (Nat.add_le_add_left y1 1)
  dsimp only [f,e,g] at x d q z q2 t1
  simp only [localDepth,i.1,j,Nat.add_zero,x,q.1,d,localMax]
  exact ⟨rfl,by omega⟩

def heightCells (w : Nat) (g : Input) : List Run → Nat × Nat
  | [] => (0,1)
  | r::rs =>
    let a := localDepth w g r.start r.seams
    let b := heightCells w g rs
    let u := minus w a.1.2.length b.1 0
    (if u.1.2=0 then a.1.2.length else b.1,a.2+b.2+u.2+a.1.2.length+2)

def heightPrice (n w : Nat) := localMax n w+w+4*n+3

theorem height_cells (h : readBits3 s = some I) (ok : I.Legal) (l : Room s.length w)
    (u : ∀ r ∈ R, r.start+r.seams ≤ H I) :
    let g := extract I
    (heightCells w g R).1 = g.height R ∧ g.height R ≤ 4*s.length ∧
    (heightCells w g R).2 ≤ 1+R.length*heightPrice s.length w := by
  induction R with
  | nil => simp [heightCells,Input.height]
  | cons r rs ih =>
    have z := ih (fun _ m => u _ (List.mem_cons_of_mem _ m))
    have g := local_depth h ok l (u r (by simp))
    have f := levels_le (extract I) r.start r.seams
    rw [(size ok).1] at f
    have := rows_le h
    have := small w
    unfold Room at l
    have m := borrow (show ((extract I).levelsAt r.start r.seams).length < 2^w by omega)
      (show (extract I).height rs < 2^w by omega)
    simp only [heightCells,g.1,z.1,m.1,m.2.2,Input.height,List.length_cons,
      Nat.succ_mul rs.length,heightPrice] at z ⊢
    split <;> exact ⟨by omega,by omega,by omega⟩

end Wiring.Phase.Guards.Front.Cost
