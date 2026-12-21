import PhaseLegalRows

/-! Full legality check for an arbitrarily decoded stream. Tests
the open overflow range and the closed probe constraints separately. -/
open Lean.Grind Std RN open Unified
namespace Wiring.Phase.Guards.Front.Cost
open Unified.Rails.Endpoint Unified.Rails.Endpoint.Upper
open Wiring.Phase.Slices
variable {I : Instance} {s : Bits.Stream} {n : Nat} {σ : Bool} {F : Rank.Format}
variable {w : Nat} {q : Rat}

def allowed (w : Nat) (F : Rank.Format) (q : Rat) :=
  let a := compareWall w F q (-Unified.limit F-1)
  let b := compareWall w F q (Unified.limit F)
  (a.1.2 && b.1.1,a.2+b.2+2)

def allowedMax (w : Nat) := 2*wallMax w+2

theorem allowed_ok (p : formatCharge F ≤ n) (l : Room n w) (a : Small n q) :
    ((allowed w F q).1 ↔ Unified.Inside F q) ∧ (allowed w F q).2 ≤ allowedMax w := by
  have := Unified.limit_pos F
  have b := compare_wall p l.large a (Int.le_refl _) (by omega)
  have c := compare_wall p l.large a (by omega) (Int.le_refl _)
  simp only [allowed,b.1,c.1,allowedMax]
  exact ⟨by simp [Unified.Inside],by omega⟩

def validColumn (w : Nat) (I : Instance) (t : Fin 3) :=
  let a := allowed w (fmt I) (I.body.lo t)
  let b := allowed w (fmt I) (I.body.hi t)
  let d := less w (I.source t) (I.body.lo t)
  let e := less w (I.body.hi t) (I.source t)
  let f := less w (I.target t) (I.body.lo t)
  let g := less w (I.body.hi t) (I.target t)
  (a.1 && b.1 && !(d.1 || e.1 || f.1 || g.1),a.2+b.2+d.2+e.2+f.2+g.2+6)

def validMax (w : Nat) := 2*allowedMax w+4*lessMax w+6

theorem valid_column (h : readBits3 s = some I) (l : Room s.length w) (t : Fin 3) :
    ((validColumn w I t).1 ↔
      Unified.Inside (fmt I) (I.body.lo t) ∧ Unified.Inside (fmt I) (I.body.hi t) ∧
      I.body.lo t ≤ I.source t ∧ I.source t ≤ I.body.hi t ∧
      I.body.lo t ≤ I.target t ∧ I.target t ≤ I.body.hi t) ∧
      (validColumn w I t).2 ≤ validMax w := by
  obtain ⟨i,j,x,y⟩ := input_bound h t
  have p : formatCharge (fmt I) ≤ s.length := read_charge h 0
  have a := allowed_ok p l i
  have b := allowed_ok p l j
  have d := less_ok l.large x i
  have e := less_ok l.large j x
  have f := less_ok l.large y i
  have g := less_ok l.large j y
  simp only [validColumn,d.1,e.1,f.1,g.1,Bool.and_eq_true,a.1,b.1,Bool.not_eq_true',
    Bool.or_eq_false_iff,decide_eq_false_iff_not,validMax]
  exact ⟨by grind,by omega⟩

def validate (w : Nat) (I : Instance) :=
  let a := allRows w I
  let z := scan (validColumn w I) (List.finRange 3)
  (a.1 && z.1.all id,a.2+z.2+5)

def validateMax (n w : Nat) := n*rowMax w+2*n+1+3*validMax w+5

theorem validate_ok (h : readBits3 s = some I) (l : Room s.length w) :
    ((validate w I).1 ↔ I.Legal) ∧ (validate w I).2 ≤ validateMax s.length w := by
  obtain ⟨e,b⟩ := all_rows h l
  have u := valid_column h l
  have y := Input.sum_le (L:=List.finRange 3) (f:=fun t => (validColumn w I t).2)
    (fun t _ => (u t).2)
  rw [List.length_finRange] at y
  simp only [validate,scan_spec,validateMax,e]
  refine ⟨?_,by omega⟩
  have g (i) := (u i).1
  rw [← Classify.legal_iff]
  simp only [Classify.legal,Bool.and_eq_true,List.all_map,List.all_eq_true,
    Function.comp_apply,id_eq,List.mem_finRange,true_implies,g,decide_eq_true_eq]
  have z := (decoded_form h).1
  exact ⟨fun ⟨a,b⟩ => ⟨⟨z,a⟩,b⟩,fun ⟨⟨_,a⟩,b⟩ => ⟨a,b⟩⟩

end Wiring.Phase.Guards.Front.Cost
