import RN32Proof.CriticalValue
open Lean.Grind Std
namespace RN
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
variable {d : Nat} {S : VecD K d → Prop} {p q : VecD K d}
variable {W : CutsD K d} {w : List K} {x y z : K}
variable {a b c r s t : K} {γ : K → VecD K d}

/-- The distance is attained by a member of the actual complement. A
boundary point in its closure alone does not witness this predicate. -/
def NearestBadD (S : VecD K d → Prop) (p : VecD K d) (c : K) :=
  ∃ y, ¬ S y ∧ ClosedBallD p c y ∧
    ∀ z, ¬ S z → ∀ t, 0 ≤ t → ClosedBallD p t z → c ≤ t

theorem ClearanceD.contact (h : ClearanceD S p c) : SafeMargin S c p ↔ ¬ NearestBadD S p c := by
  constructor
  · rintro safe ⟨y,bad,near,_⟩
    exact bad (safe y near)
  intro no y near
  exact Classical.byContradiction (fun bad => no ⟨y,bad,near,h.interpret.1⟩)

theorem ClearanceD.closed (h : ClearanceD S p c) (n : 0 ≤ t) :
    SafeMargin S t p ↔ t ≤ c ∧ (t = c → ¬ NearestBadD S p c) := by
  constructor
  · intro m
    constructor
    · by_cases pos : 0 < t
      · exact (h.2 _ pos).mp (fun y v => m y (fun i => by have := v i; grind))
      have := h.1; grind
    intro eq; subst t; exact h.contact.mp m
  rintro ⟨le,eq⟩
  by_cases a : t = c
  · rw [a]; exact h.contact.mpr (eq a)
  exact fun y near => (h.2 c (by grind)).mpr (by grind) y (fun i => by have := near i; grind)

theorem ClearanceD.lipschitz (h : ClearanceD S p a) (k : ClearanceD S q b)
    (n : 0 ≤ r) (near : ClosedBallD p r q) : a-b ≤ r ∧ b-a ≤ r := by
  have one {p q : VecD K d} {a b : K} (v : ClearanceD S p a) (w : ClearanceD S q b)
      (m : ClosedBallD p r q) : a-b ≤ r := by
    have := w.1
    by_cases h : 0 < a-r
    · have t := (w.2 (a-r) h).mp (fun y hy => (v.2 a (by grind)).mpr (by grind)
        y (fun i => by have := m i; have := hy i; grind))
      grind
    grind
  exact ⟨one h k near,one k h (fun i => by have := near i; grind)⟩

theorem inside_marginD (complete : CompleteD K) (n : 0 ≤ r) :
    InteriorD (SafeMargin S r) = SafeMargin (InteriorD S) r := by
  funext x
  apply propext
  constructor
  · rintro ⟨e,he,u⟩ y a
    refine ⟨e,he,?_⟩
    intro z b
    exact u (fun i => x i+(z i-y i)) (fun i => by have := b i; grind) z
      (fun i => by have := a i; grind)
  intro h
  obtain ⟨e,he,m⟩ := expandMargin complete n h
  exact ⟨e,he,fun y hy z hz => m z (fun i => by have := hy i; have := hz i; grind)⟩

theorem margin_unionD (complete : CompleteD K) (n : 0 ≤ r) :
    SafeMargin (InteriorD S) r p ↔ ∃ s, r < s ∧ SafeMargin S s p := by
  constructor
  · intro h
    obtain ⟨e,he,m⟩ := expandMargin complete n h
    exact ⟨r+e,by grind,m⟩
  rintro ⟨s,m,v⟩ y hy
  exact ⟨s-r,by grind,fun z hz => v z fun i => by have := hy i; have := hz i; grind⟩

end RN
