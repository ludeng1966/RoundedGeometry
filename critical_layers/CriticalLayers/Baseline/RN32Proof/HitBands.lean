import RN32Proof.ComputePins
open Lean.Grind Std
namespace RN
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
variable {d : Nat} {S : VecD K d → Prop} {p q : VecD K d}
variable {W : CutsD K d} {w : List K} {x y z : K}
variable {a b c r s t : K} {γ : K → VecD K d}

/-- Project a cube directly against the sign class of a sample. The
closed test keeps a singleton sitting at an endpoint. The open test
rejects any class whose only possible contact is at an endpoint. -/
def OpenHitD (w : List K) (x y r : K) :=
  0 < r ∧ ∀ a ∈ w, (y ≤ a → x-r < a) ∧ (a ≤ y → a < x+r)
def ClosedHitD (w : List K) (x y r : K) :=
  0 ≤ r ∧ ∀ a ∈ w, (y < a → x-r < a) ∧ (a < y → a < x+r) ∧
    (y = a → x-r ≤ a ∧ a ≤ x+r)

theorem closed_hitD :
    ClosedHitD w x y r ↔ ∃ z, SameBand w z y ∧ x-r ≤ z ∧ z ≤ x+r := by
  constructor
  · rintro ⟨n,h⟩
    by_cases l : y < x-r
    · refine ⟨x-r,?_,by grind,by grind⟩
      intro a ha
      have := h a ha; grind
    by_cases u : x+r < y
    · refine ⟨x+r,?_,by grind,by grind⟩
      intro a ha
      have := h a ha; grind
    exact ⟨y,fun _ _ => ⟨Iff.rfl,Iff.rfl⟩,by grind,by grind⟩
  rintro ⟨z,c,l,u⟩
  exact ⟨by grind,fun a ha => by have := c a ha; grind⟩

theorem open_hitD :
    OpenHitD w x y r ↔ ∃ z, SameBand w z y ∧ x-r < z ∧ z < x+r := by
  constructor
  · rintro ⟨n,h⟩
    by_cases l : y ≤ x-r
    · obtain ⟨e,he,g⟩ := cut_gapD w (x-r)
      obtain ⟨δ,a,b,c⟩ : ∃ δ : K, 0 < δ ∧ δ < e ∧ δ < r := by
        by_cases q : r ≤ e
        · exact ⟨r/2,by grind⟩
        exact ⟨e/2,by grind⟩
      refine ⟨x-r+δ,?_,by grind,by grind⟩
      intro v hv
      have := g v hv; have := h v hv; grind
    by_cases u : x+r ≤ y
    · obtain ⟨e,he,g⟩ := cut_gapD w (x+r)
      obtain ⟨δ,a,b,c⟩ : ∃ δ : K, 0 < δ ∧ δ < e ∧ δ < r := by
        by_cases q : r ≤ e
        · exact ⟨r/2,by grind⟩
        exact ⟨e/2,by grind⟩
      refine ⟨x+r-δ,?_,by grind,by grind⟩
      intro v hv
      have := g v hv; have := h v hv; grind
    exact ⟨y,fun _ _ => ⟨Iff.rfl,Iff.rfl⟩,by grind,by grind⟩
  rintro ⟨z,c,l,u⟩
  exact ⟨by grind,fun a ha => by have := c a ha; grind⟩

def hitAxisD (closed : Bool) (w : List Rat) (x y u : Rat) : Bool :=
  if closed then
    decide (0 ≤ u) && w.all fun a => decide
      ((y < a → x-u < a) ∧ (a < y → a < x+u) ∧ (y=a → x-u ≤ a ∧ a ≤ x+u))
  else
    decide (0 < u) && w.all fun a => decide ((y ≤ a → x-u < a) ∧ (a ≤ y → a < x+u))

theorem eval_closedD (l : List Rat) (a b u : Rat) :
    hitAxisD true l a b u = true ↔
    ClosedHitD (l.map (ratLineD (K:=K))) (ratLineD a) (ratLineD b) (ratLineD u) := by
  have eq (x y : Rat) : ratLineD (K:=K) x = ratLineD y ↔ x=y := by
    have := rat_ltD (K:=K) x y; have := rat_ltD (K:=K) y x; grind
  have z := (rationalLineD (K:=K)).order 0 u
  rw [rationalLineD.zero] at z
  simp only [hitAxisD,ite_true,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,ClosedHitD,z,
    List.forall_mem_map,← rat_subD,rationalLineD.add,rat_ltD,eq,rationalLineD.order]

theorem eval_openD (l : List Rat) (a b u : Rat) :
    hitAxisD false l a b u = true ↔
    OpenHitD (l.map (ratLineD (K:=K))) (ratLineD a) (ratLineD b) (ratLineD u) := by
  simp only [hitAxisD,Bool.false_eq_true,ite_false,Bool.and_eq_true,decide_eq_true_eq,
    List.all_eq_true,OpenHitD,rat_positiveD,List.forall_mem_map,← rat_subD,
    rationalLineD.add,rat_ltD,rationalLineD.order]

end RN
