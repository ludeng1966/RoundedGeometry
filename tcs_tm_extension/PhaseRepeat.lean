import PhaseErase

/-! A short segment is compiled once. On a long segment we compute
the quotient and remainder together, emit k schedule bits and compile
only the initial period and the residual tail. -/
open Unified
namespace Wiring.Phase.Guards.Front.Cost
open Unified.Rails.Endpoint Unified.Rails.Endpoint.Upper
open Wiring.Phase.Slices
variable {I : Instance} {s : Bits.Stream} {n : Nat} {σ : Bool} {F : Rank.Format}
variable {w : Nat} {r x y : Int} {c : Rule} {j k : Nat}
open Serial
open DAG Input
variable {g : Input} {a m t e p N C : Nat} {S : List Nat}

def repeatCells (w k p extra : Nat) (part : Builder) : Builder := fun a m =>
  let d := minus w m (2*p) 0
  if d.1.2=0 then
    let r := divide w p w m
    let t := Serial.cut w m r.1.2
    let u := plus w a t.1 0
    let l := part a p
    let h := part u.1 r.1.2
    let code := binary k r.1.1
    (.join (.share l.1 code) h.1,extra+d.2+r.2+t.2+u.2+(k+1)+l.2+h.2+2)
  else
    let h := part a m
    (h.1,extra+d.2+h.2+1)

def repeatMax (w : Nat) := quantum w + 4*w+7

theorem repeat_cells {f : Builder} {part : Nat → Nat → Plan g.Table}
    {t : Nat → Nat → Nat} {extra : Nat} (h : Charges g N C f part t)
    (u : N < 2^w) (b : 2*p < 2^w) (v : 0<p) (l : k ≤ w)
    (cost : extra+repeatMax w ≤ C) :
    Charges g N C (repeatCells w k p extra f)
      (repeatPlan (g:=g) k p part) (repeatJobs p t) := by
  intro a m sz
  have m0 : m < 2^w := by omega
  have b0 : p < 2^w := by omega
  have d := borrow m0 b
  unfold repeatMax at cost
  simp only [repeatCells,repeatPlan,repeatJobs,d.1,d.2.2]
  by_cases e : 2*p ≤ m
  · have z := (costs m0 b0).2.2.2 v
    have r := divide_ok m0 v b0
    rw [r] at z
    dsimp only at z
    have i := cut_ok m0 (Nat.lt_trans (Nat.mod_lt m v) b0)
    have q := Nat.mod_add_div m p
    rw [Nat.mul_comm] at q
    have x : m-m%p=m/p*p := by omega
    have y : m-m/p*p=m%p := by omega
    have j := plus_ok (show a<2^w by omega) (show m/p*p<2^w by omega) (Nat.zero_le 1)
    have f1 := h a p (by omega)
    have f2 := h (a+m/p*p) (m%p) (by omega)
    simp only [e,↓reduceIte,r,i,x,y,j,Nat.add_zero,f1.1,f2.1,skeleton,Nat.add_mul]
    exact ⟨trivial,by omega⟩
  have g1 := h a m sz
  simp only [e,↓reduceIte,g1.1,Nat.add_mul,Nat.one_mul]
  exact ⟨trivial,by omega⟩

def topCells (w e : Nat) : List Nat → Nat × Nat
  | [] => (e,1)
  | x::xs =>
    let r := topCells w e xs
    let h := minus w x r.1 0
    (if h.1.2=0 then x else r.1,h.2+r.2+1)

def SmallLevels (n : Nat) (S : List Nat) :=
  S.length ≤ 4*n ∧ ∀ x ∈ S, x ≤ n+1

theorem top_cells (l : Room n w) (h : SmallLevels n S) (p : e ≤ n+1) :
    (topCells w e S).1 = coarsest e S ∧ coarsest e S ≤ n+1 ∧
      (topCells w e S).2 ≤ 1+S.length*(w+2) := by
  induction S with
  | nil => simp [topCells,coarsest,p]
  | cons x xs ih =>
    have a := h.2 x (by simp)
    have b := ih ⟨Nat.le_trans (by simp) h.1,fun y m => h.2 y (List.mem_cons_of_mem _ m)⟩
    have := small w
    unfold Room at l
    have d := borrow (show x<2^w by omega) (show coarsest e xs < 2^w by omega)
    simp only [topCells,b.1,d.1,d.2.2,coarsest,List.length_cons,Nat.succ_mul xs.length]
    split <;> exact ⟨by omega,by omega,by omega⟩

def periodCells (w e t : Nat) :=
  let x := Serial.cut w t e
  let p := Serial.shift 2 x.1
  (p.1,x.2+p.2+1)

theorem period_cells (l : Room n w) (h : t ≤ n+1) (p : e ≤ n+1) :
    (periodCells w e t).1 = periodSteps e t ∧ (periodCells w e t).2 ≤ 2*w+4 ∧
    2*periodSteps e t < 2^w := by
  have := small w
  unfold Room at l
  have z := cut_ok (show t<2^w by omega) (show e<2^w by omega)
  have f := period_width (e:=e) h
  simp only [periodCells,z,shift_ok]
  exact ⟨rfl,by omega,Serial.fits (n:=n+3) (by rw [Nat.pow_succ];omega) (by omega)⟩

end Wiring.Phase.Guards.Front.Cost
