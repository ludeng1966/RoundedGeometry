import PhaseInspect

/-! A clocked lower-bound search. The proof uses only the known
interval of the call. Predicates outside the interval are irrelevant. -/
open Unified
namespace Wiring.Phase.Guards.Front.Cost
open Unified.Rails.Endpoint Unified.Rails.Endpoint.Upper
open Wiring.Phase.Slices
variable {I : Instance} {s : Bits.Stream} {n : Nat} {σ : Bool} {F : Rank.Format}
variable {w : Nat} {r x y : Int} {c : Rule} {j k : Nat}
open Serial

def seekCells (w : Nat) (p : Nat → Bool × Nat) : Nat → Nat → Nat → Nat × Nat
  | 0,a,_ => (a,1)
  | t+1,a,b =>
    let h := minus w a b 0
    if h.1.2=0 then (a,h.2+1) else
      let z := plus w a b 0
      let m := z.1/2
      let e := plus w m 0 1
      let u := p m
      let v := if u.1 then seekCells w p t e.1 b else seekCells w p t a m
      (v.1,h.2+z.2+e.2+u.2+v.2+3)

theorem seek_cells {f : Nat → Bool} {p : Nat → Bool × Nat} {M a b B : Nat}
    (bound : ∀ i < M, (p i).1=f i ∧ (p i).2 ≤ B)
    (sz : M < 2^w) (aa : a ≤ b) (bb : b ≤ M) (k : Nat) :
    (seekCells w p k a b).1 = (bisect f k a b).1 ∧
      (seekCells w p k a b).2 ≤ w+2+(bisect f k a b).2*(3*w+6+B) := by
  induction k generalizing a b with
  | zero => simp [seekCells,bisect]
  | succ k ih =>
    have l : a < 2^w := by omega
    have u : b < 2^w := by omega
    have q := borrow l u
    rw [seekCells,bisect]
    by_cases j : a<b
    · have t : (a+b)/2 < M := by omega
      have y := bound _ t
      have o := ih (a:=(a+b)/2+1) (b:=b) (by omega) bb
      have v := ih (a:=a) (b:=(a+b)/2) (by omega) (by omega)
      have nz : (minus w a b 0).1.2 ≠ 0 := mt q.1.mp (by omega)
      have e := plus_ok (Nat.lt_trans t sz) (y:=0) (by omega) (Nat.le_refl 1)
      cases i : f ((a+b)/2) <;>
        simp only [j,nz,↓reduceIte,plus_ok l u (Nat.zero_le 1),Nat.add_zero,e,y.1,i,
          Bool.false_eq_true,q.2.2,Nat.succ_mul (bisect ..).2] <;>
        constructor <;> first | exact v.1 | exact o.1 | omega
    simp [j,q.1,show b≤a by omega,q.2.2]

def locateCells (w : Nat) (F : Rank.Format) (r : Int) (j : Nat) (c : Rule) :=
  seekCells w (inspectCells w F r j c) (steps c.axis.len) 0 c.axis.len

def locatePrice (w : Nat) := 3*w+6+inspectMax w

theorem locate_cells (p : formatCharge F ≤ n) (l : Large n w)
    (a : r.natAbs ≤ Rank.K F+1) (b : (r+j).natAbs ≤ Rank.K F+1)
    (m : LegalRule F c) :
    (locateCells w F r j c).1 = (locate F c (tick F (r+j))).1 ∧
      (locateCells w F r j c).2 ≤ w+2+(locate F c (tick F (r+j))).2*locatePrice w := by
  have t : c.axis.len < 2^(n+1) := by
    have u := rank_limit p
    unfold LegalRule Unified.limit at m
    unfold Axis.len; rw [Nat.pow_succ]; omega
  exact seek_cells (fun _ h => inspect_cells p l a b m h)
    (Serial.lift t (by unfold Large at l; omega)) (Nat.zero_le _) (Nat.le_refl _) _

def rankCells (w : Nat) (g : Input) (c : Rule) (j : Nat) : Int × Nat :=
  let z := locateCells w g.fmt g.origin j c
  let t := add w c.axis.a z.1
  let a := add w t.1 (if c.bump then 0 else -1)
  (a.1,a.2+t.2+z.2+2)

def rankPrice (w : Nat) := 5*w+10

theorem rank_cells (h : readBits3 s = some I) (ok : I.Legal) (l : Large s.length w)
    (m : c ∈ (extract I).rules) (u : j ≤ lengthY I) :
    let g := extract I
    (rankCells w g c j).1 = g.pos c j ∧
      (rankCells w g c j).2 ≤ rankPrice w + (locate g.fmt c (g.Y j)).2 * locatePrice w := by
  have p : formatCharge (fmt I) ≤ s.length := read_charge h 0
  have r := rule_ok ok m
  have y := bounds ok 0
  have e := (box I 0).valid
  have b : (box I 0).a.natAbs ≤ Rank.K (fmt I)+1 := by omega
  have a : ((box I 0).a+j).natAbs ≤ Rank.K (fmt I)+1 := (rank_def I j) ▸ anchor_width ok u
  have t := locate_cells p l b a r
  have d := rank_limit p
  let g := extract I
  let z := (locate g.fmt c (g.Y j)).1
  have lo : (locateCells w g.fmt g.origin j c).1 = z := t.1
  have hi : (locateCells w g.fmt g.origin j c).2 ≤ w+2+(locate g.fmt c (g.Y j)).2*locatePrice w := t.2
  obtain ⟨_,lb,ub,_⟩ := locate_ok g.fmt c (g.Y j)
  change c.axis.a-1 ≤ c.axis.a+z-1 at lb
  change c.axis.a+z-1 ≤ c.axis.b at ub
  unfold LegalRule Unified.limit at r
  unfold Large at l
  have sz : (z:Int).natAbs ≤ 2^(s.length+1) := by rw [Nat.pow_succ];omega
  have f := add_ok (x:=c.axis.a) (fits (n:=s.length) (by omega) (by omega : s.length<w))
    (fits sz (by omega))
  have one : (if c.bump then (0:Int) else -1).natAbs < 2^w := by
    have := small w; split <;> omega
  have i := add_ok (x:=c.axis.a+z) (fits (n:=s.length) (by omega) (by omega : s.length<w)) one
  change (rankCells w g c j).1 = g.pos c j ∧
    (rankCells w g c j).2 ≤ rankPrice w + (locate g.fmt c (g.Y j)).2 * locatePrice w
  simp only [rankCells,lo,f.1,i.1,rankPrice]
  refine ⟨?_,by omega⟩
  change c.axis.a+z+(if c.bump then (0:Int) else -1) = c.axis.a+z-1+c.bump.toNat
  cases c.bump <;> simp <;> omega

end Wiring.Phase.Guards.Front.Cost
