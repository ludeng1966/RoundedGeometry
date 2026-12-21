import PhaseRepeat

/-! An implementation of the recursive plan builder. Each dispatch
includes finding the maximum, the period, comparison with the anchor
level, and a full scan for removing that level. The grid split and the
binary powering schedule are charged independently. -/
open Unified
namespace Wiring.Phase.Guards.Front.Cost
open Unified.Rails.Endpoint Unified.Rails.Endpoint.Upper
open Wiring.Phase.Slices
variable {I : Instance} {s : Bits.Stream} {n : Nat} {σ : Bool} {F : Rank.Format}
variable {w : Nat} {r x y : Int} {c : Rule} {j k : Nat}
open Serial
open DAG Input
variable {g : Input} {a m t e p N C : Nat} {S : List Nat}

def nearCells (w e t : Nat) :=
  let z := plus w e 0 1
  let r := minus w z.1 t 0
  (decide (r.1.2=0),z.2+r.2+1)

theorem near_cells (l : Room n w) (b : t ≤ n+1) (p : e ≤ n+1) :
    (nearCells w e t).1 = decide (t≤e+1) ∧ (nearCells w e t).2 ≤ 2*w+3 := by
  have := small w
  unfold Room at l
  have u := plus_ok (show e < 2^w by omega) (show 0 < 2^w by omega) (Nat.le_refl 1)
  have z := borrow (show e+1<2^w by omega) (show t<2^w by omega)
  simp only [nearCells,u,Nat.add_zero,z.1,z.2.2]
  exact ⟨trivial,by omega⟩

def subdivideCells (w : Nat) (g : Input) (t : Nat) (part : Builder) : Builder := fun a m =>
  let q := gridRuns w g a t m
  let r := batch part q.1
  (r.1,q.2+r.2+1)

def dispatchMax (n w : Nat) := (1+4*n*(w+2))+(2*w+4)+(2*w+3)+4*n+5
def jobMax (n w : Nat) :=
  dispatchMax n w + repeatMax w + gridCost w + localMax n w + 8

theorem subdivide_cells {f : Builder} {part : Nat → Nat → Plan (extract I).Table}
    {jobs : Nat → Nat → Nat} (h : readBits3 s = some I) (ok : I.Legal)
    (l : Room s.length w) (e : t ≤ s.length+1)
    (u : Charges (extract I) (H I) (jobMax s.length w) f part jobs) :
    Charges (extract I) (H I) (jobMax s.length w) (subdivideCells w (extract I) t f)
      ((extract I).subdivide t part) ((extract I).splitJobs t jobs) := by
  intro a m v
  obtain ⟨g,y,b⟩ := grid_runs h ok l e v
  have z := batch_ok u (by unfold jobMax;omega) _ b
  simp only [subdivideCells,subdivide,splitJobs,g,z.1,Nat.add_mul,Nat.one_mul]
  have c : gridCost w+1 ≤ jobMax s.length w := by unfold jobMax;omega
  exact ⟨trivial,by omega⟩

def dispatch (w : Nat) (g : Input) (k e : Nat) : Nat → List Nat → Builder
  | 0,_ => repeatCells w k 2 1 sweepBuild
  | d+1,S =>
    let t := topCells w e S
    let p := periodCells w e t.1
    let b := nearCells w e t.1
    let F := if b.1 then sweepBuild
      else subdivideCells w g (t.1-1) (dispatch w g k e d (S.erase t.1))
    repeatCells w k p.1 (t.2+p.2+b.2+S.length+5) F

theorem dispatch_ok (h : readBits3 s = some I) (ok : I.Legal)
    (l : Room s.length w) (d : Nat) (p : e ≤ s.length+1) (u : k ≤ w)
    (a : SmallLevels s.length S) :
    let g := extract I
    Charges g (H I) (jobMax s.length w) (dispatch w g k e d S)
       (g.recurse k e d S) (g.jobs e d S) := by
  have b : H I < 2^w := Nat.lt_trans (Nat.lt_succ_self _) (y_bits h ok l)
  have z : 1 ≤ jobMax s.length w := by unfold jobMax;omega
  have f := sweep_build (extract I) (H I) z
  dsimp only
  induction d generalizing S with
  | zero =>
    intro i n r
    have y : 2*2 < 2^w := by have := small w; unfold Room at l; omega
    have g : 1+repeatMax w ≤ jobMax s.length w := by unfold jobMax;omega
    rw [dispatch,recurse,jobs]
    exact repeat_cells f b y (by decide) u g i n r
  | succ d ih =>
    obtain ⟨x,y,v⟩ := top_cells l a p
    obtain ⟨q,c,g⟩ := period_cells l y p
    obtain ⟨i,j⟩ := near_cells l y p
    have t := Nat.mul_le_mul_right (w+2) a.1
    have cost : (topCells w e S).2 + (periodCells w e (coarsest e S)).2 +
        (nearCells w e (coarsest e S)).2 + S.length+5 +repeatMax w ≤ jobMax s.length w := by
      have := a.1;unfold jobMax dispatchMax;omega
    have hv : SmallLevels s.length (S.erase (coarsest e S)) :=
      ⟨Nat.le_trans List.length_erase_le a.1,fun _ m => a.2 _ (List.mem_of_mem_erase m)⟩
    have hy := subdivide_cells (t:=coarsest e S-1) h ok l (by omega) (ih hv)
    intro m n r
    simp only [dispatch,x,q,i,decide_eq_true_eq,recurse,jobs]
    split
    · exact repeat_cells f b g (period_pos ..) u cost _ _ r
    exact repeat_cells hy b g (period_pos ..) u cost _ _ r

def segmentCells (w : Nat) (g : Input) (k d : Nat) : Builder := fun a m =>
  let L := localDepth w g a m
  let r := dispatch w g k L.1.1 d L.1.2 a m
  (r.1,L.2+r.2+1)

theorem rules_bound (h : readBits3 s = some I) (ok : I.Legal) :
    (extract I).rules.length ≤ 4*s.length := by
  rw [(size ok).1];have := rows_le h;omega

theorem segment_cells (h : readBits3 s = some I) (ok : I.Legal) (l : Room s.length w)
    (k d : Nat) (u : k≤w) :
    let g := extract I
    Charges g (H I) (jobMax s.length w) (segmentCells w g k d)
       (g.segment k d) (g.segmentJobs d) := by
  dsimp only
  intro a m r
  have b := local_depth h ok l r
  have p := (at_block h ok l (j:=a) (by omega)).2.2.2
  have t : SmallLevels s.length ((extract I).levelsAt a m) :=
    ⟨Nat.le_trans (levels_le ..) (rules_bound h ok),fun _ b => level_width h ok b⟩
  have e := dispatch_ok h ok l d p u t a m r
  simp only [segmentCells,b.1,e.1,segmentJobs,segment,Nat.add_mul,Nat.one_mul]
  have v : localMax s.length w +1 ≤ jobMax s.length w := by unfold jobMax; omega
  exact ⟨trivial,by omega⟩

end Wiring.Phase.Guards.Front.Cost
