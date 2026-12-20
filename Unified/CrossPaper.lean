import RN32Proof
import RoundedGuards
import Unified.Agreement
import Unified.ComponentMaps
import Unified.Levels
import Unified.PromiseLanguages

/-!
Endpoint tests and component counts.
From the R4.7 bridge, integrated into the shared proof root.
-/
open Lean.Grind Std
namespace CrossPaper
open RN Wiring Wiring.Frame Margin Unified

/-- A count before and after adding a connected band. The contacts are
confined to the two marked components. The marks themselves must be present. -/
structure Marked (P : Prop) (n m : Nat) : Prop where
  same : P → n = m
  split : ¬P → n = m+1

theorem marked_band {X : Type} {S B : X → Prop} {E : X → X → Prop}
    {p q : X} {n m : Nat} {P : Prop}
    (finite : FiniteOn S) (hp : S p) (hq : S q) (bp : B p) (bq : B q)
    (conn : ∀ x, B x → Walk E B x p)
    (contact : ∀ x y, S x → B y → (x = y ∨ E x y ∨ E y x) →
      Walk E S x p ∨ Walk E S x q)
    (readout : Walk E S p q ↔ P)
    (before : Count S (Walk E S) n)
    (after : Count (Unite S B) (Walk E (Unite S B)) m) : Marked P n m := by
  obtain ⟨k,b,u,v⟩ := add_band finite hp hq bp bq conn contact
  have bm := after.unique (walkClasses _ _) b
  constructor
  · intro h
    exact (before.unique (walkClasses _ _) (u (readout.mpr h))).trans bm.symm
  intro h
  have a := before.unique (walkClasses _ _) (v (fun r => h (readout.mp r)))
  omega

theorem Marked.parity {P : Prop} {n m : Nat} (h : Marked P n m) :
    ((n+m)%2=0 ↔ P) ∧ ((n+m)%2=1 ↔ ¬P) := by
  by_cases a : P
  · have := h.same a
    simp [a]
    omega
  have := h.split a
  simp [a]
  omega

variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
variable {d : Nat} {S : VecD K d → Prop} {p q : VecD K d} {W : CutsD K d}
variable {o : Option (Rat × Bool)} {r : K}

/-- For a successful prepared rational solve, an accepted margin
certificate has exactly the interpretation specified by the returned pair.
The query denominator may differ from the one used by the solver. -/
theorem prepared_agreement (complete : CompleteD K) {file eps cert : String}
    (out : RN.preparedRationalD file = .ok o)
    (ok : RN.verifyAllMargins file eps cert = .ok ()) :
    Unified.Legacy.Agrees K file eps cert o := by
  have exact_out : Unified.Legacy.exact file = .ok o := by
    rw [Unified.Legacy.exact_eq complete, ← RN.prepared_rationalD]
    exact out
  exact Unified.Legacy.certificate_agreement complete exact_out ok

def Gap (S : VecD K d → Prop) (p q : VecD K d) (r : K) :=
  ArcD (SafeMargin S r) p q ∧ ¬ ArcD (SafeMargin (InteriorD S) r) p q

/-- Characterize the closed bit without a precondition that r is optimal. -/
theorem gap_iff (complete : CompleteD K) (grid : OnGrid W S)
    (spec : AnswerSpecD S p q o) (ne : 0 ≤ r) :
    Gap S p q r ↔ Endpoint o r true := by
  unfold Gap
  rw [(grid.closed_grid ne).arc_iff_poly complete,(grid.strict_grid ne).arc_iff_poly complete]
  change ErodedPathD S p q r ∧ ¬ ErodedPathD (InteriorD S) p q r ↔ _
  rw [closed_report complete grid spec ne,strict_report complete grid spec ne]
  constructor
  · exact fun a => Unified.maximum a.1 a.2
  rintro ⟨a,rfl,h⟩
  refine ⟨⟨ne,Or.inr ⟨h,rfl⟩⟩,?_⟩
  rintro ⟨b,c,j,k⟩
  cases j
  grind

/-- The limiting test uses a single polygonal path below a positive endpoint. -/
theorem open_iff (complete : CompleteD K) (grid : OnGrid W S)
    (box : BoxBoundD S) (spec : AnswerSpecD S p q o) (pos : 0 < r) :
    (PolyD (AllLowerD S r) p q ∧ ¬ ArcD (SafeMargin S r) p q) ↔ Endpoint o r false := by
  obtain ⟨a,b⟩ := limit_triangleD (p:=p) (q:=q) complete grid box pos
  rw [← b,← a]
  constructor
  · rintro ⟨below,no⟩
    have ne : 0 ≤ r := by grind
    have z := Unified.excluded spec ne
      (fun v => no ((spec.spectrum r).mpr v).2)
      (fun s n h => (spec.spectrum s).mp ⟨n,below s n h⟩)
    exact (z.resolve_left (fun h => by have := h.1; grind)).2
  rintro ⟨c,rfl,rfl⟩
  change CriticalD S p q (ratLineD c) ∧ _ at spec
  exact ⟨spec.1.below,fun path => Bool.false_ne_true (spec.2.mpr path)⟩

/-- Three pre/post counts read out the two endpoint alternatives. -/
theorem marked_endpoints (complete : CompleteD K) (grid : OnGrid W S)
    (box : BoxBoundD S) (spec : AnswerSpecD S p q o) (pos : 0 < r)
    {n₁ m₁ n₀ m₀ nL mL : Nat}
    (i : Marked (ArcD (SafeMargin (InteriorD S) r) p q) n₁ m₁)
    (c : Marked (ArcD (SafeMargin S r) p q) n₀ m₀)
    (l : Marked (PolyD (AllLowerD S r) p q) nL mL) :
    (Endpoint o r true ↔ (n₁+m₁)%2=1 ∧ (n₀+m₀)%2=0) ∧
    (Endpoint o r false ↔ (n₀+m₀)%2=1 ∧ (nL+mL)%2=0) := by
  rw [← gap_iff complete grid spec (show 0≤r by grind),
      ← open_iff complete grid box spec pos,i.parity.2,c.parity.1,c.parity.2,l.parity.1]
  unfold Gap
  exact ⟨and_comm,and_comm⟩

open Unified.Rails
variable {f : Formula} {t : Nat} {e : K}

/-- The unfilled instance and the translated union use the same format and box. -/
abbrev body (K : Type) [LE K] [LT K] [Field K] (f : Formula) (t : Nat) :=
  ShiftedPhysical f K t (words f false 0)

def RootGap (K : Type) [LE K] [LT K] [Field K] (f : Formula) (t : Nat) :=
  Gap (body K f t) (ShiftedProbe f K t (start f)) (ShiftedProbe f K t (stop f)) (step K f t)

def CleanOptimum (K : Type) [LE K] [LT K] [Field K] (f : Formula) (t : Nat) :=
  ∃ γ, RunsD (body K f t) (ShiftedProbe f K t (start f)) (ShiftedProbe f K t (stop f)) γ ∧
    MinimumD (body K f t) γ (step K f t) ∧
    ∀ a, 0 ≤ a → a ≤ 1 → ClearanceD (body K f t) (γ a) (step K f t) →
      ¬ NearestBadD (body K f t) (γ a) (step K f t)

theorem root_gap_iff (complete : CompleteD K) (f : Formula) (t : Nat) :
    RootGap K f t ↔ Truth f := by
  have ne : 0 ≤ step K f t := by have := step_pos K f t; grind
  unfold RootGap Gap body
  rw [exact_closed complete ne,exact_strict complete ne]
  grind

theorem root_contact (complete : CompleteD K) (f : Formula) (t : Nat) :
    RootGap K f t ↔ CleanOptimum K f t := by
  have b : BoxBoundD (body K f t) := by
    unfold body
    rw [← Unified.Rails.semantics,← Unified.Program.semantics]
    exact Diagram.bounded _
  have pos := step_pos K f t
  constructor
  · intro g
    have crit := critical complete t ((root_gap_iff complete f t).mp g)
    exact (attained_iff_no_contactD complete (by decide) b crit pos).mp g.1
  rintro ⟨γ,path,_⟩
  exact (root_gap_iff complete f t).mpr
    ((raw_iff complete f t).mp ⟨γ,path.start,path.stop,path.valid,path.cont⟩)

theorem union_exists (complete : CompleteD K) (f : Formula) (t : Nat) (σ : Bool)
    (ne : 0 ≤ e) (small : 2*e < step K f t) :
    ∃ n, ComponentsD (Erode (ShiftedPhysical f K t (parallelCopy f)) σ e) n := by
  have g := (program f t (parallelCopy f)).diagram.grid (K:=K)
  rw [Unified.Program.semantics,Unified.Rails.semantics] at g
  obtain ⟨c,b,_,s⟩ := broad_counts complete f
  exact ⟨c+b,(count_equiv complete (on_grid_erode g ne σ)).mpr (s t σ e ne small).2.2⟩

/-- Either track of the translated union, queried strictly below half the
threshold, determines the discrepancy of the two unfilled probe tests at
the threshold itself. No count at that threshold is assumed. -/
theorem parity_gap (complete : CompleteD K) {σ : Bool} {n : Nat}
    (ne : 0 ≤ e) (small : 2*e < step K f t)
    (hc : ComponentsD (Erode (ShiftedPhysical f K t (parallelCopy f)) σ e) n) :
    n%2=0 ↔ RootGap K f t := by
  have g := (program f t (parallelCopy f)).diagram.grid (K:=K)
  rw [Unified.Program.semantics,Unified.Rails.semantics] at g
  have actual := (count_equiv complete (on_grid_erode g ne σ)).mp hc
  obtain ⟨c,b,rel,s⟩ := broad_counts complete f
  have eq := components_unique actual (s t σ e ne small).2.2
  rw [root_gap_iff complete]
  rcases rel with ⟨yes,same⟩|⟨no,diff⟩ <;> simp [*] <;> omega

theorem parity_answer (complete : CompleteD K) {σ : Bool} {n : Nat}
    (ne : 0 ≤ e) (small : 2*e < step K f t)
    (hc : ComponentsD (Erode (ShiftedPhysical f K t (parallelCopy f)) σ e) n) :
    solve f t = if n%2=0 then some (step Rat f t,true) else none := by
  rw [exact_answer complete,← step_eq]
  have link := (parity_gap complete ne small hc).trans (root_gap_iff complete f t)
  have h := evaluate_iff f
  split <;> split <;> first | rfl | grind

theorem unit_gap (complete : CompleteD K) (f : Formula) :
    let t := prec f + 1
    let p := ShiftedProbe f K t (start f)
    let q := ShiftedProbe f K t (stop f)
    (ArcD (SafeMargin (body K f t) 1) p q ↔ Truth f) ∧
      ¬ ArcD (SafeMargin (InteriorD (body K f t)) 1) p q := by
  have size : step K f (prec f+1) = 1 := by
    simpa [Semiring.pow_zero] using (scale_clear (K:=K) f 0)
  dsimp only [body]
  have ne : (0:K) ≤ 1 := by grind
  rw [exact_closed complete ne,exact_strict complete ne,size]
  grind


/-- A fixed pair of radii. The lower-radius count is on the union;
the unit-radius gap, the contact condition and the solver are on W. -/
theorem unit_readout (complete : CompleteD K) (f : Formula) (σ : Bool) :
    let t := prec f + 1
    ∃ n, ComponentsD (Erode (ShiftedPhysical f K t (parallelCopy f)) σ (1/4)) n ∧
      (n%2=0 ↔ RootGap K f t) ∧ (n%2=0 ↔ CleanOptimum K f t) ∧
      solve f t = if n%2=0 then some (1,true) else none := by
  let t := prec f + 1
  have size : step K f t = 1 := by
    simpa [Semiring.pow_zero] using (scale_clear (K:=K) f 0)
  have exactSize : step Rat f t = 1 := by
    simpa [Semiring.pow_zero] using (scale_clear (K:=Rat) f 0)
  have ne : (0:K) ≤ 1/4 := by grind
  have small : (2:K)*(1/4) < step K f t := by rw [size]; grind
  obtain ⟨n,h⟩ := union_exists complete f t σ ne small
  have gap := parity_gap complete ne small h
  refine ⟨n,h,gap,gap.trans (root_contact complete f t),?_⟩
  exact (parity_answer complete ne small h).trans (by rw [exactSize])

end CrossPaper
