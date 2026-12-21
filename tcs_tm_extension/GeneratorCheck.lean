import GeneratorRead
import BitArithmetic

/-! Exact image tests on all input words. Encoding a provisional
formula or a provisional chain and checking equality is polynomial. -/
namespace Uniform
open Counting Wiring.Rows
variable {X Y Z : Type} {E : Env X} {G : Env Y} {u v : X → Word}
variable {i j n : Nat} {a b : CNF} {x : Chain}
namespace Generator

theorem rest_fast (p : Calc E u) : Calc E (fun x => rest (u x)) := p.drop p.front.succ

theorem positive_fast (p : Calc E u) : Num E (fun x => positive (u x)) :=
  (Num.const 1).max p.front

theorem mark_fast {f : X → Nat} (r : Num E f) (p : Calc E u) :
    Visible E (fun x => mark (f x) (u x)) := by
  have v := p.tail.val.min r.pred.binary
  exact ⟨r.recover v (fun _ => Nat.le_trans (Nat.min_le_right ..) (Nat.sub_le ..)),p.head false⟩

theorem formula_fast (p : Calc E u) : Formula E (fun x => formula (u x)) := by
  have v := positive_fast p
  have w := rest_fast p
  refine ⟨v,positive_fast w,?_⟩
  intro Y G r j i e z t _ _
  have m := (v.digitWidth (fun x => (formula (u x)).vars)).succ.lift e
  exact mark_fast (v.lift e) ((((rest_fast w).lift e).field z ((Num.const 3).mul m)).field t m)

theorem formula_project : Fast id (fun w => formulaCode (formula w)) := by
  intro X E u p;exact (formula_fast (u:=u) p).write

theorem chain_project : Fast id (fun w => chainCode (chain w)) := by
  intro X E u p
  change Calc E u at p
  have z := p.tail.tail
  have b := formula_fast (rest_fast z)
  exact (Calc.const [false,true]).append ((b.prec.max z.front).header.append b.write)

def isFormula (w : Word) := decide (formulaCode (formula w)=w)
def isChain (w : Word) := decide (chainCode (chain w)=w)

theorem isFormula_iff (w : Word) : isFormula w=true ↔ ∃ a,formulaCode a=w := by
  rw [isFormula,decide_eq_true_eq]
  exact ⟨fun a => ⟨_,a⟩,by rintro ⟨a,rfl⟩;exact formula_write _⟩

theorem isChain_iff (w : Word) : isChain w=true ↔ ∃ z,chainCode z=w := by
  rw [isChain,decide_eq_true_eq]
  exact ⟨fun a => ⟨_,a⟩,by rintro ⟨a,rfl⟩;exact chain_write _⟩

theorem isFormula_fast : Fast id (fun w => [isFormula w]) := by
  intro X E x p; exact (formula_project (x:=x) p).equal p

theorem isChain_fast : Fast id (fun w => [isChain w]) := by
  intro X E x p;exact (chain_project (x:=x) p).equal p

theorem tests : TM.Computes id (fun w => [isFormula w]) ∧ TM.Computes id (fun w => [isChain w]) :=
  ⟨TM.computes_iff.mpr isFormula_fast,TM.computes_iff.mpr isChain_fast⟩

end Generator
end Uniform
