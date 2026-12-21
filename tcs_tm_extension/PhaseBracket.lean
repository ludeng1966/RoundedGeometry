import PhaseCompare

/-! A bracket stores the selected rank and both adjacent comparisons.
The choices for probe pins and the two neighboring marks can be read
from this one record. -/
open Lean.Grind Std RN open Unified
namespace Wiring.Phase.Guards.Front.Cost
open Unified.Rails.Endpoint Unified.Rails.Endpoint.Upper
open Wiring.Phase.Slices
variable {I : Instance} {s : Bits.Stream} {n : Nat} {σ : Bool} {F : Rank.Format}
variable {w : Nat} {q : Rat}

structure Bracket where
  rank : Int
  left : Bool × Bool
  right : Bool × Bool

def canonical (F : Rank.Format) (q : Rat) : Bracket :=
  let i := quickIndex F q
  ⟨i,(decide (q<Unified.cut F (i-1)),decide (Unified.cut F (i-1)<q)),
     (decide (q<Unified.cut F i),decide (Unified.cut F i<q))⟩

def bracket (w n : Nat) (F : Rank.Format) (q : Rat) :=
  let i := quickCells w n F q
  let m := Serial.add w i.1 (-1)
  let a := compareWall w F q m.1
  let b := compareWall w F q i.1
  (Bracket.mk i.1 a.1 b.1,i.2+m.2+a.2+b.2+1)

def bracketBase (w : Nat) := lookupBase w + 2*w+4+2*wallMax w
def bracketMax (w n : Nat) := bracketBase w + (n+2)*lookupPrice w

theorem bracket_ok (p : formatCharge F ≤ n) (l : Large n w) (a : Small n q)
    (ok : Unified.Inside F q) :
    (bracket w n F q).1 = canonical F q ∧
      (bracket w n F q).2 ≤ bracketMax w n := by
  have t := quick_cells p l a
  have m := Nat.mul_le_mul_right (lookupPrice w) (quick_ok p q).2.1
  have i : -Unified.limit F ≤ quickIndex F q ∧ quickIndex F q ≤ Unified.limit F := by
    rw [quick_eq]
    exact (inside_iff F q).mp ok
  have b := compare_wall p l a (r:=quickIndex F q-1) (by omega) (by omega)
  have c := compare_wall p l a (r:=quickIndex F q) (by omega) (by omega)
  have g := rank_limit p
  unfold Large at l
  unfold Unified.limit at i
  have u := Serial.add_ok (x:=quickIndex F q) (y:=(-1))
    (Serial.fits (n:=n) (by omega) (by omega : n<w)) (by have := Serial.small w; omega)
  have e : quickIndex F q+(-1) = quickIndex F q-1 := by omega
  simp only [bracket,t.1,u.1,e,b.1,c.1,canonical,bracketMax,bracketBase]
  exact ⟨trivial,by omega⟩

def Bracket.alternate (x : Bracket) :=
  if tied x.left then x.rank-1 else if tied x.right then x.rank+1 else x.rank

def Bracket.candidates (x : Bracket) :=
  if tied x.left then [x.rank,x.rank-1] else
    if tied x.right then [x.rank,x.rank+1] else [x.rank]

theorem candidates_ok (F : Rank.Format) (q : Rat) :
    (canonical F q).candidates = choices F q := by
  simp only [canonical,Bracket.candidates,tie_ok,decide_eq_true_eq,choices]

def marksAt (a : Int) (x : Bracket) :=
  [(x.rank-a).toNat,(x.alternate-a).toNat]

theorem marks_ok (I : Instance) (q : Rat) :
    marksAt (start I 0) (canonical (fmt I) q) = flanks I q := by
  simp only [marksAt,Bracket.alternate,canonical,tie_ok,decide_eq_true_eq,flanks]

theorem start_stop (ok : I.Legal) (t : Fin 3) : start I t ≤ stop I t := by
  obtain ⟨a,b,c⟩ := (legal_parts ok).2.2 t
  rw [start,stop,quick_eq,quick_eq]
  exact cell_order (Unified.unit_pos _)
    ((extended_iff (K:=Rat) ((inside_iff _ _).mp a)).mp rfl)
    ((extended_iff ((inside_iff _ _).mp b)).mp rfl) ((rationalLineD.order ..).mpr c)

end Wiring.Phase.Guards.Front.Cost
