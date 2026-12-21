import TuringImage

/-! Two-pillar theorem for deterministic multitape transducers and
fixed-length witnesses. The signed count hypothesis is restricted
to legal generators on one fixed track. -/
namespace Uniform
open Counting
variable {X Y Z : Type} {μ : X → Nat} {f g h : X → Nat} {m n k i j : Nat}
variable {E : Env X} {G : Env Y} {F : Env Z} {r : Y → X}
variable {u v w : X → Word} {x : X} {s : Bank}
variable {a b : X → Bool}
open Wiring.Rows
variable {A B : Type} {enc : A → Word} {src : B → Word} {r₁ r₂ : A → Nat}
namespace TM
variable {p : Program} {t : Tape} {act : Action} {r₀ : Store} {β : Bool} {prog : Machine}
variable {l₁ l₂ : X → List Sym} {τ τ' τ₀ : X → Tape} {z : X → Sym} {c : X → State}
open Lean.Grind Std RN
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
variable {σ : Bool} {counter : Chain → Nat}

theorem gap_iff {u : A → Int} : Gap enc u ↔ Uniform.Gap enc u := by
  simp only [Gap,Uniform.Gap,sharp_iff]

theorem np_iff (L : Word → Prop) : NP L ↔ Uniform.NP L := by
  simp only [NP,Uniform.NP,sharp_iff]

theorem spp_iff (L : Word → Prop) : SPP L ↔ Uniform.SPP L := by
  simp only [SPP,Uniform.SPP,gap_iff]

theorem parsimonious (p : Sharp enc r₁) :
    ∃ R : A → CNF, Computes enc (fun x => formulaCode (R x)) ∧ ∀ x, (R x).K=r₁ x := by
  obtain ⟨R,t,b⟩ := (sharp_iff.mp p).cnf
  exact ⟨R,computes_of (Fast.machine t),b⟩

theorem gap_barrier (complete : CompleteD K) (correct : CorrectChain K σ counter)
    (member : Gap chainCode (fun x => counter x)) :
    ∀ L, NP L → SPP L := by
  intro L h
  exact (spp_iff L).mpr
    (Uniform.gap_barrier complete correct (gap_iff.mp member) L ((np_iff L).mp h))

theorem sharp_barrier (complete : CompleteD K) (correct : CorrectChain K σ counter)
    (member : Sharp chainCode counter) :
    ∀ L, NP L → SPP L :=
  gap_barrier complete correct (gap_iff.mpr (sharp_iff.mp member).gap)

theorem sharp_hard (complete : CompleteD K) (correct : CorrectChain K σ counter)
    (f : Word → Nat) (p : Sharp id f) : Metric id chainCode counter f :=
  metric_of (Uniform.sharp_hard complete correct f (sharp_iff.mp p))

theorem formula_complete :
    Sharp formulaCode CNF.K ∧
    ∀ f : Word → Nat, Sharp id f →
      ∃ R : Word → CNF, Computes id (fun x => formulaCode (R x)) ∧ ∀ x, (R x).K=f x :=
  ⟨sharp_of cnf_counts.sharp,fun _ => parsimonious⟩

theorem one_query (complete : CompleteD K) (correct : CorrectChain K σ counter) :
    Metric chainCode formulaCode CNF.K counter ∧
    Metric formulaCode chainCode counter CNF.K :=
  ⟨metric_of (uniform_query complete correct).2.1,metric_of (uniform_query complete correct).2.2⟩

def once (write post : Program) (q t : Nat → Nat) (oracle : Word → Word) (x : Word) :=
  let request := answer write (q x.length) x []
  let reply := oracle request
  answer post (t (x.length+reply.length)) x reply

def Agrees (enc : A → Word) (f : A → Nat) (oracle : Word → Word) :=
  ∀ a, oracle (enc a) = binary (f a)

theorem consistent {f : A → Nat} (p : Sharp enc f) :
    ∃ oracle, Agrees enc f oracle := by
  obtain ⟨c,q,t,_,_,h⟩ := p
  exact ⟨fun x => binary (paths c q t x),fun a => congrArg binary (h a)⟩

theorem Metric.program {c : B → Nat} (h : Metric enc src c r₁) :
    ∃ (w v : Program) (q t : Nat → Nat), Poly q ∧ Poly t ∧
      ∀ oracle, Agrees src c oracle → ∀ x, once w v q t oracle (enc x) = binary (r₁ x) := by
  obtain ⟨g,d,⟨w,q,p,h⟩,⟨m,t,b,z⟩,_,v⟩ := h
  refine ⟨w,m,q,t,p,b,fun oracle e x => ?_⟩
  simp only [once,h,e _,z,binary_ok,v]

theorem chain_oracle : ∃ oracle, Agrees chainCode chainCount oracle := by
  obtain ⟨oracle,h⟩ := consistent formula_complete.1
  obtain ⟨w,v,q,t,_,_,e⟩ := (metric_of Uniform.one_query.metric).program
  exact ⟨once w v q t oracle,e _ h⟩

theorem two_pillars (complete : CompleteD K) (σ : Bool) :
    CorrectChain K σ chainCount ∧
    Sharp formulaCode CNF.K ∧
    Computes formulaCode (fun x => binary x.offset) ∧
    Metric chainCode formulaCode CNF.K chainCount ∧
    (∀ f : Word → Nat, Sharp id f → Metric id chainCode chainCount f) ∧
    (Gap chainCode (fun x => chainCount x) → ∀ L, NP L → SPP L) := by
  have g := count_correct complete σ
  exact ⟨g,formula_complete.1,computes_of offset_time.machine,
    (one_query complete g).1,sharp_hard complete g,gap_barrier complete g⟩

end TM
end Uniform
