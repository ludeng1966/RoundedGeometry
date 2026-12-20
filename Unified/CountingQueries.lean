import Unified.PromiseQReduction
import Unified.RobustRails

/-! Exact counts on the original translated pair. This instance has
no unit-endpoint bypass. The input is the ordinary QBF bit stream. -/
open Lean.Grind Std Wiring Wiring.Frame RN Margin
namespace Unified.Rails.CountingQueries
open Endpoint.Q Endpoint.Bits
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]

def shiftBy (s : Stream) (z : Nat) := prec (toFormula s)+1+z
def counted (s : Stream) (z : Nat) (σ : Bool) (e : K) :=
  let f := toFormula s
  Components (Erode (ShiftedPhysical f K (shiftBy s z) (parallelCopy f)) σ e)
def reachable (s : Stream) (z : Nat) (σ : Bool) (e : K) :=
  let f := toFormula s
  let t := shiftBy s z
  ArcD (Erode (ShiftedPhysical f K t (words f false 0)) σ e)
    (ShiftedProbe f K t (start f)) (ShiftedProbe f K t (stop f))

theorem query_size (s : Stream) (z : Nat) :
    (parallelCopy (toFormula s)).length ≤ 1008*s.length+952 ∧
    shiftBy s z ≤ 134*s.length+242+z := by
  have := program_cost s
  have := (encoding_bounds (toFormula s) (shiftBy s z)).1
  have := (format_size (toFormula s)).1
  unfold shiftBy; omega

theorem stream_queries (complete : CompleteD K) (E : K) :
    ∃ z, ∀ s σ (e : K), 0 ≤ e → e ≤ E →
      (reachable s z σ e ↔ AcceptTree s) ∧ (∃ n, counted s z σ e n) ∧
      ∀ n, counted s z σ e n → (AcceptTree s ↔ n%2 = 0) ∧ (¬ AcceptTree s ↔ n%2 = 1) := by
  obtain ⟨z,h⟩ := uniform_window complete E
  refine ⟨z,?_⟩
  intro s σ e l u
  obtain ⟨c,b,_,k⟩ := ( (h (toFormula s)).2.2 e l u).1
  obtain ⟨r,_,_,a,m⟩ := k σ
  rw [← program_truth]
  exact ⟨r,⟨_,a⟩,m⟩

def readCounts : List Nat → Nat
  | [] => 0
  | n::ns => n%2 + 2*readCounts ns

inductive Responses (z : Nat) (σ : Bool) (e : K) : List Stream → List Nat → Prop where
  | nil : Responses z σ e [] []
  | cons {s : Stream} {n : Nat} {ss : List Stream} {ns : List Nat} :
      counted s z σ e n → Responses z σ e ss ns → Responses z σ e (s::ss) (n::ns)

/-- The zero test of each bit is supplied as a QBF. The number of
queries is exactly the output width, in least-significant-first order. -/
theorem bit_reconstruction (complete : CompleteD K) (E : K) :
    ∃ z, ∀ (σ : Bool) (e : K), 0 ≤ e → e ≤ E →
      ∀ (L : List Stream) (value : Nat), value < 2^L.length →
        (∀ i (h : i < L.length), AcceptTree L[i] ↔ (value / 2^i)%2 = 0) →
        (∃ ns, Responses z σ e L ns) ∧
        ∀ ns, Responses z σ e L ns →
          ns.length = L.length ∧ readCounts ns = value := by
  obtain ⟨z,h⟩ := stream_queries complete E
  refine ⟨z,?_⟩
  intro σ e l u L
  induction L with
  | nil =>
    intro w b _
    exact ⟨⟨[],.nil⟩,by intro ns v; cases v; simp [readCounts]; simp at b; omega⟩
  | cons t ts ih =>
    intro w b bits
    simp only [List.length_cons,Nat.pow_succ] at b
    have tail (i : Nat) (hi : i < ts.length) : AcceptTree ts[i] ↔ w/2/2^i%2=0 := by
      have g := bits (i+1) (by simp; omega)
      simpa only [List.getElem_cons_succ,Nat.pow_succ,Nat.mul_comm (2^i) 2,
        ← Nat.div_div_eq_div_mul] using g
    obtain ⟨⟨ns,k⟩,r⟩ := ih (w/2) (by omega) tail
    obtain ⟨_,⟨n,a⟩,d⟩ := h t σ e l u
    refine ⟨⟨n::ns,.cons a k⟩,?_⟩
    intro qs p
    cases p with
    | @cons _ n _ rest g v =>
      obtain ⟨len,eq⟩ := r rest v
      have base := bits 0 (by simp)
      simp at base
      have z := base.symm.trans (d n g).1
      rw [readCounts,eq,List.length_cons,List.length_cons,len]
      omega

end Unified.Rails.CountingQueries
