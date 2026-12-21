import SingleCall
import GeneratorGap

/-! Total one-query completeness and both directions of the GapP
criterion on the standard two-pillar generator representation. -/
namespace Uniform
open Counting Wiring.Rows
variable {X Y : Type} {E : Env X} {u v : X → Word} {j : X → Nat}
variable {A B C : Type} {enc : A → Word} {src : B → Word} {target : C → Word}
variable {a : A → Nat} {b : B → Nat} {c : C → Nat} {post : A → Nat → Nat}
variable {f g : Word → Nat} {q t : Nat → Nat}
namespace TM

open Lean.Grind Std RN
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
variable {σ : Bool} {counter : Chain → Nat}

theorem Sharp.in_one (h : Sharp id f) : OneSharp f := by
  apply one_iff.mpr
  refine ⟨f,h,metric_iff.mpr ⟨id,fun _ n => n,?_,?_,h.answer_size,fun _ => rfl⟩⟩
  · intro X E x p;exact p
  intro X E x z _ p;exact p

theorem OneSharp.reduce (h : OneSharp f) (p : Metric id id f g) : OneSharp g := by
  obtain ⟨a,b,t⟩ := one_iff.mp h
  exact one_iff.mpr ⟨a,b,p.trans t⟩

theorem OneComplete.universal (h : OneComplete f) :
    OneSharp g ↔ Metric id id f g :=
  ⟨h.2 g,fun v => h.1.reduce v⟩

theorem OneComplete.calls (h : OneComplete f) :
    OneSharp g ↔ Call f g :=
  ⟨fun k => (h.universal.mp k).call,fun k => h.universal.mpr (k.metric h.1.reply_size)⟩

theorem model_count_complete : OneComplete Generator.models := by
  refine ⟨Generator.models_sharp.in_one,?_⟩
  intro f h
  obtain ⟨b,p,q⟩ := one_iff.mp h
  obtain ⟨r,w,v⟩ := parsimonious p
  apply q.trans
  refine metric_iff.mpr ⟨fun x => formulaCode (r x),fun _ n => n,
    computes_iff.mp w,?_,?_,fun x => ?_⟩
  · intro Y G x z _ p;exact p
  · simpa only [Generator.models_code,v] using p.answer_size
  simp only [Generator.models_code,v]

theorem generator_complete : OneComplete Generator.total :=
  ⟨model_count_complete.1.reduce Generator.total_query,
    fun _ h => (model_count_complete.2 _ h).trans Generator.reverse_total⟩

theorem generator_hard (h : Sharp id f) : Metric id id Generator.total f :=
  generator_complete.2 _ h.in_one

theorem generator_universal :
    OneSharp f ↔ Metric id id Generator.total f :=
  generator_complete.universal

theorem counting_class :
    OneComplete Generator.total ∧
    (∀ f, OneSharp f ↔ Call Generator.total f) ∧
    (Gap id (fun w => (Generator.total w:Int)) ↔ ∀ L, NP L → SPP L) :=
  ⟨generator_complete,fun _ => generator_complete.calls,full_signed_iff⟩

theorem two_pillars_total (complete : CompleteD K) (σ : Bool) :
    (∀ z, Answer K z.spec σ (Generator.total (chainCode z))) ∧
    (∀ w, (¬∃z, chainCode z=w) → Generator.total w=0) ∧
    (∀ w, (¬∃a, formulaCode a=w) → Generator.models w=0) ∧
    Sharp id Generator.models ∧ Metric id id Generator.models Generator.total ∧
    OneComplete Generator.total ∧
    (∀ f, OneSharp f ↔ Call Generator.total f) ∧
    (Gap id (fun w => (Generator.total w:Int)) ↔ ∀ L, NP L → SPP L) := by
  have h := generator_complete
  refine ⟨fun z => ?_,Generator.total_reject,Generator.models_reject,Generator.models_sharp,
    Generator.total_query,h,fun _ => h.calls,full_signed_iff⟩
  rw [Generator.total_code]
  exact count_correct complete σ z

end TM
end Uniform
