import GeneratorTotal

/-! Arithmetic without any geometric field. The combinatorial serial
identity avoids a hidden assumption about truncated subtraction. -/
namespace Uniform
open Counting Wiring.Rows
variable {X Y Z : Type} {E : Env X} {G : Env Y} {u v : X → Word}
variable {i j n : Nat} {a b : CNF} {x : Chain}
namespace Generator

theorem identity (z : Chain) : chainCount z + 2^z.a.r + (decide (0<z.a.K)).toNat =
    2+z.a.offset+z.a.K := by
  have a := CNF.identity (A:=z.a) (b:=2) (p:=z.frac) (e:=by decide)
    (l:=z.low) (h:=z.high) rfl
  rw [CNF.counts] at a
  exact a

theorem recover (a : CNF) : a.recover (chainCount (tight a.dummy))=a.K := by
  have p := identity (tight a.dummy)
  change chainCount (tight a.dummy) + 2^a.dummy.r + (decide (0<a.dummy.K)).toNat =
    2+a.dummy.offset+a.dummy.K at p
  rw [CNF.double_models,CNF.double_offset,show a.dummy.r = a.r+1 from rfl,Nat.pow_succ] at p
  unfold CNF.recover
  have h : (decide (0<2*a.K)).toNat ≤ 1 := by cases decide (0<2*a.K) <;> decide
  omega

theorem generator_reduction : Reduction formulaCode chainCode chainCount CNF.K := by
  refine ⟨fun a => tight a.dummy,CNF.recover,@to_dummy,?_,?_,recover⟩
  · intro Y G x z h p;exact (read_formula (α:=x) h).inverse p
  have r : Unary formulaCode CNF.r := by
    intro Y G x h;exact (read_formula (α:=x) h).vars
  have m : Unary formulaCode CNF.m := by
    intro Y G x h;exact (read_formula (α:=x) h).rows
  apply ((((r.size.add (.const 1)).add m.size).add (.const 3)).add (.const 1)).le
  intro x
  apply binary_bound
  exact Nat.lt_of_le_of_lt (Nat.sub_le ..) (TwoPillars.size x.dummy).2

theorem reverse_total : TM.Metric id id total models :=
  (TM.metric_of (((generator_reduction.pre (g:=formula) (code:=id) formula_project).mask
    (ok:=isFormula) isFormula_fast).metric)).recode total_code

end Generator
end Uniform
