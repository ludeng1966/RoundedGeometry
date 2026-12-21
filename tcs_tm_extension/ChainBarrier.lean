import CookTableau

/-! The only complexity hypothesis in the barrier is a GapP counter
on standard generators. Closure, reduction, the model-counting
verifier, and the known terms in the identity have been derived
in the same clocked finite-control model. -/
namespace Uniform
open Counting
variable {X Y Z : Type} {μ : X → Nat} {f g h : X → Nat} {m n k i j : Nat}
variable {E : Env X} {G : Env Y} {F : Env Z} {r : Y → X}
variable {u v w : X → Word} {x : X} {s : Bank}
variable {a b : X → Bool}
open Wiring.Rows
variable {A B : Type} {enc : A → Word} {src : B → Word} {r₁ r₂ : A → Nat}
variable {t t₁ t₂ : A → Word → Bool}
variable {α : X → CNF} {m₁ : X → Mark}
open Lean.Grind Std RN
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
variable {σ : Bool}

theorem Sharp.add (a : Sharp enc r₁) (b : Sharp enc r₂) :
    Sharp enc (fun x => r₁ x+r₂ x) := (a.counts.add b.counts).sharp

theorem Sharp.pre {g : B → A} (a : Sharp enc r₁)
    (b : Fast src (fun y => enc (g y))) :
    Sharp src (fun y => r₁ (g y)) := (a.counts.comp (a:=g) @b).sharp

theorem Gap.pre {g : B → A} {z : A → Int} (a : Gap enc z)
    (b : Fast src (fun y => enc (g y))) : Gap src (fun y => z (g y)) := by
  obtain ⟨p,q,h,l,e⟩ := a
  exact ⟨_,_,h.pre (g:=g) @b,l.pre (g:=g) @b,fun x => e (g x)⟩

theorem offset_models : Sharp formulaCode (fun a => 2+a.offset+a.K) := by
  have known : Numeric formulaCode (fun a => 2+a.offset) := by
    intro Y G x p; exact (Binary.const 2).add (offset_time (x:=x) p)
  exact known.counts.sharp.add cnf_counts.sharp

theorem slice_power : Sharp formulaCode (fun a => 2^a.r) := by
  apply Counts.sharp
  apply Counts.all (r₁:=CNF.r)
  intro Y G x p;exact (read_formula (α:=x) p).vars

theorem characteristic (complete : CompleteD K) {c : Chain → Nat}
    (g : CorrectChain K σ c) (h : Gap chainCode (fun z => c z)) :
    Gap formulaCode (fun a => (decide (0<a.K)).toNat) := by
  obtain ⟨u,v,p,q,e⟩ := h.pre (g:=tight) @to_chain
  refine ⟨_,_,offset_models.add q,slice_power.add p,fun x => ?_⟩
  have d := x.serial_identity complete (g (tight x))
  have b := e x
  dsimp only at b ⊢
  omega

theorem gap_barrier (complete : CompleteD K) {c : Chain → Nat}
    (g : CorrectChain K σ c) (h : Gap chainCode (fun z => c z)) :
    ∀ L, NP L → SPP L := by
  rintro L ⟨f,p,a⟩
  obtain ⟨R,t,e⟩ := p.cnf
  refine ⟨_,(characteristic complete g h).pre (g:=R) @t,fun x => ?_⟩
  simp [a,e]
  intro b
  simp [b]

theorem sharp_barrier (complete : CompleteD K) {c : Chain → Nat}
    (g : CorrectChain K σ c) (h : Sharp chainCode c) :
    ∀ L, NP L → SPP L := gap_barrier complete g h.gap

theorem sharp_hard (complete : CompleteD K) {c : Chain → Nat}
    (g : CorrectChain K σ c) (f : Word → Nat) (p : Sharp id f) :
    Metric id chainCode c f := by
  obtain ⟨R,t,e⟩ := p.cnf
  rw [counter_eq complete g,← funext e]
  exact ((reverse_query complete σ).pre (g:=R) @t).metric

theorem two_pillars (complete : CompleteD K) (σ : Bool) :
    CorrectChain K σ chainCount ∧ Sharp formulaCode CNF.K ∧
    Metric chainCode formulaCode CNF.K chainCount ∧
    (∀ f : Word → Nat, Sharp id f → Metric id chainCode chainCount f) ∧
    (Gap chainCode (fun z => chainCount z) → ∀ L, NP L → SPP L) := by
  have g := count_correct complete σ
  exact ⟨g,cnf_counts.sharp,one_query.metric,sharp_hard complete g,gap_barrier complete g⟩

end Uniform
