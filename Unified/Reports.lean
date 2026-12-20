import Unified.Canonical
import RN32Proof.ErodedQuotient

/-! Reconcile polygonal and connected-component semantics, and deduce
both kinds of erosion queries from the single endpoint answer. -/
open Lean.Grind Std
namespace Unified
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
open RN Wiring
variable {d : Nat}
open Margin
variable {S : VecD K d → Prop} {W : CutsD K d} {p q : VecD K d}
variable {o : Option (Rat × Bool)} {e : K} {n : Nat}

theorem count_equiv (complete : CompleteD K) (grid : OnGrid W S) :
    ComponentsD S n ↔ Components S n := by
  have eq : PolyD S = SameComponentD S := by
    funext p q
    exact propext (grid.connected_iff_poly complete).symm
  unfold ComponentsD
  rw [eq]
  constructor
  · rintro ⟨l,a,b,c,h⟩
    exact ⟨l,⟨a,c,b⟩,h⟩
  rintro ⟨l,⟨a,c,b⟩,h⟩
  exact ⟨l,a,b,c,h⟩

def Beyond (o : Option (Rat × Bool)) (e : K) :=
  ∃ r a, o = some (r,a) ∧ e < ratLineD r

def Endpoint (o : Option (Rat × Bool)) (e : K) (a : Bool) :=
  ∃ r, o = some (r,a) ∧ e = ratLineD r

theorem closed_report (complete : CompleteD K) (grid : OnGrid W S)
    (spec : AnswerSpecD S p q o) (ne : 0 ≤ e) :
    ErodedPathD S p q e ↔ reportsD o e := by
  rw [← spec.spectrum,and_iff_right ne,(grid.closed_grid ne).arc_iff_poly complete]
  rfl

theorem beyond_iff (ne : 0 ≤ e) :
    Beyond o e ↔ ∃ u : K, e < u ∧ reportsD o u := by
  constructor
  · rintro ⟨r,a,rfl,h⟩
    exact ⟨(e+ratLineD r)/2,by grind,by grind,.inl (by grind)⟩
  rintro ⟨u,m,r⟩
  cases o with
  | none => contradiction
  | some v =>
    obtain ⟨v,b⟩ := v
    refine ⟨v,b,rfl,?_⟩
    simp only [reportsD] at r
    grind

theorem strict_report (complete : CompleteD K) (grid : OnGrid W S)
    (spec : AnswerSpecD S p q o) (ne : 0 ≤ e) :
    ErodedPathD (InteriorD S) p q e ↔ Beyond o e := by
  rw [← strict_margin_iff_interior complete ne,strictMargin,beyond_iff ne]
  exact exists_congr fun _ => and_congr_right fun h => closed_report complete grid spec (by grind)

theorem on_grid_erode (grid : OnGrid W S) (ne : 0 ≤ e) (σ : Bool) :
    OnGrid (shiftedD W e) (Erode S σ e) := by
  cases σ
  · exact grid.closed_grid ne
  exact grid.strict_grid ne

theorem both_reports (complete : CompleteD K) (grid : OnGrid W S)
    (spec : AnswerSpecD S p q o) (ne : 0 ≤ e) (σ : Bool) :
    PolyD (Erode S σ e) p q ↔ if σ then Beyond o e else reportsD o e := by
  cases σ
  · exact closed_report complete grid spec ne
  exact strict_report complete grid spec ne

omit [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] in
theorem maximum
    (v : reportsD o e) (h : ¬ Beyond o e) : Endpoint o e true := by
  cases o with
  | none => contradiction
  | some r =>
    obtain ⟨r,t⟩ := r
    have b : ¬e < ratLineD r := fun a => h ⟨_,_,rfl,a⟩
    simp only [reportsD] at v
    exact ⟨r,by grind,by grind⟩

theorem excluded (spec : AnswerSpecD S p q o) (n : 0 ≤ e)
    (v : ¬ reportsD o e) (lower : ∀ u : K, 0 ≤ u → u < e → reportsD o u) :
    (e = 0 ∧ o = none) ∨ (0 < e ∧ Endpoint o e false) := by
  cases o with
  | none =>
    have no : ¬ 0 < e := fun a => lower 0 (by grind) a
    exact .inl ⟨by grind,rfl⟩
  | some r =>
    obtain ⟨r,t⟩ := r
    have k := spec.1.nonneg
    have m : ¬ratLineD r < e := by
      intro lt
      have ok := lower ((ratLineD r+e)/2) (by grind) (by grind)
      simp only [reportsD] at ok
      grind
    simp only [reportsD] at v
    have eq : e = ratLineD r := by grind
    have g : t=false := by grind
    subst t
    have nz : e ≠ 0 := by
      intro bad
      have z := (lift_eq (K:=K) r 0).mp (by rw [rationalLineD.zero]; grind)
      exact spec.zero (by rw [z])
    exact .inr ⟨by grind,r,rfl,eq⟩

end Unified
