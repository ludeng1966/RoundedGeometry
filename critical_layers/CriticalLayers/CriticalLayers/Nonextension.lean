import CriticalLayers.PinExit

/-! A-R1. On a punctured interval the two-point final core is nonempty,
the closed perturbation level is empty, and every nearest-point selection
on the strict domain fails to have a limit at the deleted point. -/
open Lean.Grind Std RN Unified
namespace CriticalLayers
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
variable {d : Nat}
open Unified.Filtration
variable {S T U : VecD K d → Prop} {W : CutsD K d} {p q x y : VecD K d}
variable {a b r s t u v e : K} {c : VecD K d → K}

namespace Line.Puncture

def cut (K : Type) [Field K] : CutsD K 1 := fun _ => [-1,0,1]
def set (x : VecD K 1) := -1 ≤ x 0 ∧ x 0 ≤ 1 ∧ x 0 ≠ 0

omit [LT K] [LawfulOrderLT K] [OrderedRing K] in
theorem grid : OnGrid (cut K) set := by
  intro x y h m
  have l := h 0 (-1) (by simp [cut])
  have k := h 0 0 (by simp [cut])
  have u := h 0 1 (by simp [cut])
  unfold set at *
  grind

theorem interval : Gap (cut K) 0 (1/2) := by
  refine ⟨by grind,by grind,?_⟩
  intro i a ha b hb lt
  simp [cut] at ha hb
  grind

omit [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] in
theorem box : BoxBoundD (set (K:=K)) := by
  refine ⟨at1 (-1),at1 1,?_⟩
  intro x m i
  rw [axis x i]
  exact ⟨m.1,m.2.1⟩

theorem core (x : VecD K 1) :
    SafeOpenD set (1/2) x ↔ x 0 = -1/2 ∨ x 0 = 1/2 := by
  constructor
  · intro m
    have w := m x (fun _ => by grind)
    unfold set at w
    have left : -1/2 ≤ x 0 := by
      apply Classical.byContradiction
      intro h
      have k := (m (at1 ((x 0-1/2-1)/2)) (fun i => by
        rw [axis x i]; unfold at1; grind)).1
      unfold at1 at k
      grind
    have right : x 0 ≤ 1/2 := by
      apply Classical.byContradiction
      intro h
      have k := (m (at1 ((x 0+1/2+1)/2)) (fun i => by
        rw [axis x i]; unfold at1; grind)).2.1
      unfold at1 at k
      grind
    by_cases eq : x 0 = -1/2 ∨ x 0 = 1/2
    · exact eq
    exact False.elim ((m (at1 0) (fun i => by rw [axis x i]; unfold at1; grind)).2.2 rfl)
  intro h y near
  have := near 0
  unfold set
  rcases h with m|m <;> rw [m] at this <;> grind

theorem empty (x : VecD K 1) : ¬ SafeMargin set (1/2) x := by
  intro h
  have eq := (core x).mp (closed_into_limit x h)
  exact (h (at1 0) (fun i => by rw [axis x i]; unfold at1; rcases eq with e|e <;> rw [e] <;> grind)).2.2 rfl

theorem both_sides (l : 0 < t) (k : t ≤ 1/2) :
    InteriorD set (at1 (-t)) ∧ InteriorD set (at1 t) := by
  constructor <;> refine ⟨t/2,by grind,?_⟩ <;> intro y h <;>
    have m := h 0 <;> unfold at1 at m <;> unfold set <;> grind

theorem separated (F : VecD K 1 → VecD K 1)
    (pick : ∀ x, InteriorD set x → ∃ δ, Nearest (SafeOpenD set (1/2)) x (F x) δ)
    (l : 0 < t) (k : t ≤ 1/2) :
    F (at1 (-t)) 0 = -1/2 ∧ F (at1 t) 0 = 1/2 := by
  obtain ⟨p,q⟩ := both_sides l k
  obtain ⟨δ,a,_,m,w⟩ := pick _ p
  obtain ⟨e,b,_,n,z⟩ := pick _ q
  have i := w (at1 (-1/2)) (1/2) ((core _).mpr (.inl rfl)) (by grind)
    (fun _ => by unfold at1; grind)
  have j := z (at1 (1/2)) (1/2) ((core _).mpr (.inr rfl)) (by grind)
    (fun _ => by unfold at1; grind)
  have u := (core _).mp a
  have v := (core _).mp b
  have g := m 0
  have h := n 0
  change -t - δ ≤ _ ∧ _ ≤ -t + δ at g
  change t - e ≤ _ ∧ _ ≤ t + e at h
  grind

theorem no_limit (F : VecD K 1 → VecD K 1)
    (pick : ∀ x, InteriorD set x → ∃ δ, Nearest (SafeOpenD set (1/2)) x (F x) δ) :
    ¬∃ y, ∀ ε : K, 0 < ε → ∃ δ : K, 0 < δ ∧
      ∀ x, InteriorD set x → BallD (at1 0) δ x → BallD y ε (F x) := by
  rintro ⟨y,h⟩
  obtain ⟨δ,pos,k⟩ := h (1/3) (by grind)
  obtain ⟨t,l,lt,u⟩ := small (by grind : 0 < δ/2) (by grind : (0:K) < 1/2)
  have m := separated F pick l u
  obtain ⟨p,q⟩ := both_sides l u
  have a := k _ p (fun i => by unfold at1; grind) 0
  have b := k _ q (fun i => by unfold at1; grind) 0
  rw [m.1] at a
  rw [m.2] at b
  clear k h m p q
  grind

theorem no_extension (complete : CompleteD K) :
    ∃ c R, FlowSpec (set (K:=K)) 0 (1/2) c R ∧
      ¬∃ F : VecD K 1 → VecD K 1, ContinuousD F ∧
        ∀ x, SafeMargin (InteriorD set) 0 x → F x = R (1/2) x := by
  obtain ⟨c,R,w⟩ := quantitative_gap complete (by decide : 0 < 1) box grid interval
  refine ⟨c,R,w,?_⟩
  rintro ⟨F,cont,eq⟩
  rw [safe_zeroD] at eq
  apply no_limit F
  · intro x m
    rw [eq x m]
    exact ⟨_,w.nearest x ((interiors_from_field w.field complete x).mp m) _
      (by grind) (by grind)⟩
  refine ⟨F (at1 0),?_⟩
  intro ε pos
  obtain ⟨δ,l,k⟩ := cont (at1 0) ε pos
  exact ⟨δ,l,fun x _ => k x⟩

end Line.Puncture
end CriticalLayers
