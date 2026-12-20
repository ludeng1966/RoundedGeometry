import Unified.Program

/-! Canonicity of the endpoint answer, independently of the chosen
grid, redundant cuts, and the order in which the inputs are tested. -/
open Lean.Grind Std
namespace RN
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
variable {d : Nat} {S : VecD K d → Prop} {p q : VecD K d}
variable {a b : Option (Rat × Bool)}

theorem AnswerSpecD.unique (x : AnswerSpecD S p q a) (y : AnswerSpecD S p q b) : a=b := by
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some b => exact False.elim (x y.1.zero)
  | some a =>
    cases b with
    | none => exact False.elim (y x.1.zero)
    | some b =>
      obtain ⟨r,c⟩ := a
      obtain ⟨s,k⟩ := b
      have v := (Unified.lift_eq ..).mp (x.1.unique y.1)
      subst s
      have eq : c = k := Bool.eq_iff_iff.mpr (x.2.trans y.2.symm)
      rw [eq]

theorem AnswerSpecD.reverse (x : AnswerSpecD S p q a) : AnswerSpecD S q p a := by
  cases a with
  | none => exact fun h => x h.rev
  | some a => exact ⟨x.1.rev,x.2.trans ⟨fun v => v.rev,fun v => v.rev⟩⟩

omit [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] in
theorem AnswerSpecD.nonempty (x : AnswerSpecD S p q a) :
    a.isSome = true ↔ ArcD S p q := by
  cases a with
  | none => exact iff_of_false (by decide) x
  | some a => exact iff_of_true rfl x.1.zero

theorem AnswerSpecD.zero (x : AnswerSpecD S p q a) :
    a = some (0,false) → False := by
  rintro rfl
  have m := x.1.zero
  have n := x.2
  rw [rationalLineD.zero,safe_zeroD] at n
  have := n.mpr m
  contradiction

end RN
open Lean.Grind Std
namespace Unified
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
open RN Wiring
variable {d : Nat}

theorem invariant (complete : CompleteD K) (dim : 0 < d) {g h : Diagram d}
    (eq : g.Region (K:=K) = h.Region) (a b : VecD Rat d) : g.solve a b = h.solve a b := by
  have m := g.correct complete dim a b
  rw [eq] at m
  exact m.unique (h.correct complete dim a b)

theorem symmetric (complete : CompleteD K) (dim : 0 < d) (g : Diagram d)
    (a b : VecD Rat d) : g.solve a b = g.solve b a :=
  (g.correct complete dim a b).reverse.unique (g.correct complete dim b a)

end Unified
