import GeneratorCheck

/-! Canonical totalization. On a malformed generator or formula,
the new total function has value zero. -/
namespace Uniform
open Counting Wiring.Rows
variable {X Y Z : Type} {E : Env X} {G : Env Y} {u v : X → Word}
variable {i j n : Nat} {a b : CNF} {x : Chain}
variable {A B : Type} {enc : A → Word} {src : B → Word}
variable {f : Word → Nat} {ok : Word → Bool} {r : A → Nat} {z : B → Nat}

theorem Counts.mask (p : Counts id f) (q : Fast id (fun w => [ok w])) :
    Counts id (fun w => if ok w then f w else 0) := by
  obtain ⟨r,t,h,b,e⟩ := p
  refine ⟨r,fun w a => ok w && t w a,h,?_,?_⟩
  · intro Y G x u a v l
    have y : Bit G (fun j => ok (x j)) := q (x:=x) a
    exact y.and (b (x:=x) a v l)
  intro x
  cases h : ok x <;> simp [h,e,tally_false]

theorem TM.Sharp.mask (p : TM.Sharp id f) (q : Fast id (fun w => [ok w])) :
    TM.Sharp id (fun w => if ok w then f w else 0) :=
  TM.sharp_of (((TM.to_counts p).mask (ok:=ok) q).sharp)

theorem TM.Gap.mask {f : Word → Int} (p : TM.Gap id f) (q : Fast id (fun w => [ok w])) :
    TM.Gap id (fun w => if ok w then f w else 0) := by
  obtain ⟨a,b,l,r,e⟩ := p
  refine ⟨_,_,l.mask (ok:=ok) q,r.mask (ok:=ok) q,?_⟩
  intro x;cases h : ok x <;> simp [e,h]

theorem Reduction.mask {p : B → Nat} (h : Reduction id src p f)
    (q : Fast id (fun w => [ok w])) :
    Reduction id src p (fun w => if ok w then f w else 0) := by
  obtain ⟨g,d,c,t,b,e⟩ := h
  refine ⟨g,fun w n => if ok w then d w n else 0,c,?_,b,fun w => by simp only [e]⟩
  intro Y G x z h p
  have l : Bit G (fun y => ok (x y)) := q (x:=x) h
  exact l.bin (t (x:=x) h p) (.const 0)

theorem TM.Metric.recode {c : Word → Nat} (h : TM.Metric enc src z r)
    (e : ∀ b, c (src b)=z b) : TM.Metric enc id c r := by
  obtain ⟨g,d,p,t,b,a⟩ := h
  exact ⟨fun y => src (g y),d,p,t,by simpa only [e] using b,fun x => by rw [e,a]⟩

namespace Generator

def models (w : Word) := if isFormula w then (formula w).K else 0
def total (w : Word) := if isChain w then chainCount (chain w) else 0

theorem determined {y : Word → Word} (c : TM.Agrees enc r y) {a b : A} (h : enc a=enc b) :
    r a=r b := by
  have e := c a
  rw [h,c b] at e
  simpa using congrArg val e.symm

theorem models_code (a : CNF) : models (formulaCode a)=a.K := by
  obtain ⟨y,h⟩ := TM.consistent TM.formula_complete.1
  rw [models,ite_eq_left ((isFormula_iff _).mpr ⟨a,rfl⟩)]
  exact determined h (formula_write a)

theorem total_code (z : Chain) : total (chainCode z)=chainCount z := by
  obtain ⟨y,h⟩ := TM.chain_oracle
  rw [total,ite_eq_left ((isChain_iff _).mpr ⟨z,rfl⟩)]
  exact determined h (chain_write z)

theorem total_reject (w : Word) (h : ¬∃z,chainCode z=w) : total w=0 := by
  rw [total,ite_eq_right (mt (isChain_iff _).mp h)]

theorem models_reject (w : Word) (h : ¬∃a,formulaCode a=w) : models w=0 := by
  rw [models,ite_eq_right (mt (isFormula_iff _).mp h)]

theorem models_sharp : TM.Sharp id models :=
  (TM.sharp_of (cnf_counts.sharp.pre (g:=formula) (src:=id) formula_project)).mask
    (ok:=isFormula) isFormula_fast

theorem total_query : TM.Metric id id models total :=
  (TM.metric_of (((Uniform.one_query.pre (g:=chain) (code:=id) chain_project).mask
    (ok:=isChain) isChain_fast).metric)).recode models_code

end Generator
end Uniform
