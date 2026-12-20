import Unified.Overflow

/-! Clear two denominators once before entering the rank search.
This is an executable refinement of the same comparisons, including
the two sentinels and every tie. -/
open Lean.Grind Std
namespace Unified
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
open RN Wiring
attribute [local instance] Semiring.natCast Ring.intCast
variable {F : Rank.Format} {x : Rat} {i j : Int}

def fastLeft (F : Rank.Format) (n d i : Int) :=
  let v := (code F i + code F (i+1)) * d
  decide (n < v ∨ n = v ∧ i%2=0)

def quickIndex (F : Rank.Format) (x : Rat) : Int :=
  let u := unitOf Rat F
  let n := 2*x.num*(u.den:Int)
  let d := (x.den:Int)*u.num
  lower (fastLeft F n d) (-limit F-1) (limit F+1)

def quickRound (F : Rank.Format) (x : Rat) : Option Int :=
  let k := quickIndex F x
  if finite F k then some k else none

theorem denominator_pos (x : Rat) : 0 < ((x.den:Int) : Rat) :=
  OrderedRing.pos_intCast_of_pos _ (by have := x.den_nz; omega)

theorem numerator (x : Rat) : (x.num:Rat) = x * ((x.den:Int):Rat) := by
  have t := Rat.num_divInt_den x
  rw [Rat.divInt_eq_div] at t
  have nz := denominator_pos x
  exact (Field.div_mul_cancel (x:=(x.num:Rat)) (y:=((x.den:Int):Rat)) (by grind)).symm.trans
    (by rw [t])

theorem compare_cleared (x u : Rat) (v : Int) :
    let n := 2*x.num*(u.den:Int)
    let w := v*((x.den:Int)*u.num)
    (n < w ↔ 2*x < (v:Rat)*u) ∧ (n = w ↔ 2*x = (v:Rat)*u) := by
  have p := OrderedRing.mul_pos (denominator_pos x) (denominator_pos u)
  have eq {a b c : Rat} (hc : 0 < c) : a*c = b*c ↔ a=b :=
    ⟨fun h => cancel_mul hc h,fun h => congrArg (· * c) h⟩
  dsimp only
  rw [← Rat.intCast_lt_intCast,← Rat.intCast_inj]
  simp only [Rat.intCast_mul,Rat.intCast_ofNat,numerator]
  rw [show 2*(x*((x.den:Int):Rat))*((u.den:Int):Rat) =
      2*x*(((x.den:Int):Rat)*((u.den:Int):Rat)) by grind,
    show (v:Rat)*(((x.den:Int):Rat)*(u*((u.den:Int):Rat))) =
      (v:Rat)*u*(((x.den:Int):Rat)*((u.den:Int):Rat)) by grind,
    Field.IsOrdered.mul_lt_mul_iff_of_pos_right p,eq p]
  simp

theorem fastLeft_eq (F : Rank.Format) (x : Rat) :
  fastLeft F (2*x.num*((unitOf Rat F).den:Int))
    ((x.den:Int)*(unitOf Rat F).num) = left F x := by
  funext i
  apply Bool.eq_iff_iff.mpr
  obtain ⟨l,r⟩ := compare_cleared x (unitOf Rat F) (code F i+code F (i+1))
  simp only [fastLeft,left,Mixed.Format.first,decide_eq_true_eq,l,r]
  simp only [projected,Mixed.Format.value,Rat.intCast_add,Semiring.right_distrib]

theorem quick_eq (F : Rank.Format) (x : Rat) : quickIndex F x = extended F x := by
  simp only [quickIndex,extended,fastLeft_eq]

theorem quick_round (F : Rank.Format) (x : Rat) : quickRound F x = round F x := by
  simp only [quickRound,round,quick_eq]

end Unified
