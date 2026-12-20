import ComponentCount
import RN32Proof.GridSearch
import Erosion
import Unified.Memo

/-! Extract rational representatives of all components. A flood runs
once per represented component, never once per pair of sample points. -/
open Lean.Grind Std
namespace Unified
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
open RN Wiring
variable {d : Nat}

open Margin
namespace Quotients
variable {S : VecD K d → Prop} {V : CutsD Rat d} {f : VecD Rat d → Bool}
variable {a b : VecD Rat d} {u : Rat} {n : Nat}

section
variable {X B : Type} {R : X → X → Prop} {P : X → Prop}

def pick (mark : X → B) (test : B → X → Bool) : Nat → List X → List X
  | 0, _ => []
  | _+1, [] => []
  | n+1, x::xs =>
      let same := mark x
      x :: pick mark test n (xs.filter fun y => !test same y)

/-- The list can repeat a point. The output cannot repeat its class. -/
theorem pick_reps (rel : Classes P R) (mark : X → B) (test : B → X → Bool)
    (ok : ∀ x, P x → ∀ y, P y → (test (mark x) y = true ↔ R x y))
    (L : List X) (inside : ∀ x ∈ L, P x) (fuel : L.length ≤ n) :
    Reps (fun y => y ∈ L) R (pick mark test n L) := by
  induction n generalizing L with
  | zero =>
    have e : L = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst L
    exact ⟨by simp [pick],by simp,by simp [pick]⟩
  | succ n ih =>
    cases L with
    | nil => exact ⟨by simp [pick],by simp,by simp [pick]⟩
    | cons a as =>
      let rest := as.filter (fun b => !test (mark a) b)
      have sub (x) (hx : x ∈ rest) : x ∈ a::as :=
        List.mem_cons_of_mem _ (List.mem_filter.mp hx).1
      have short : rest.length ≤ as.length := List.length_filter_le ..
      have r := ih rest (fun x hx => inside x (sub _ hx)) (by simp at fuel; omega)
      have m := inside a (List.mem_cons_self ..)
      change Reps _ _ (a :: pick mark test n rest)
      refine ⟨?_,?_,List.pairwise_cons.mpr ⟨?_,r.distinct⟩⟩
      · intro x hx
        rcases List.mem_cons.mp hx with eq|hx
        · exact eq ▸ List.mem_cons_self ..
        exact sub _ (r.inside x hx)
      · intro x hx
        have sx := inside x hx
        rcases List.mem_cons.mp hx with rfl|v
        · exact ⟨_,List.mem_cons_self ..,rel.refl _ sx⟩
        by_cases same : test (mark a) x = true
        · exact ⟨_,List.mem_cons_self ..,rel.flip ((ok a m x sx).mp same)⟩
        obtain ⟨y,hy,e⟩ := r.covers x (List.mem_filter.mpr ⟨v,by simp [same]⟩)
        exact ⟨y,List.mem_cons_of_mem _ hy,e⟩
      intro x hx eq
      have hx' := r.inside x hx
      have miss := (List.mem_filter.mp hx').2
      rw [(ok a m x (inside x (sub x hx'))).mpr eq] at miss
      contradiction

end

def domain (V : CutsD Rat d) (f : VecD Rat d → Bool) := (thinPointsD V).filter f

def lookup (L : List (VecD Rat d)) (y : VecD Rat d) :=
  L.any fun x => decide (∀ i, x i = y i)

theorem lookup_iff (L : List (VecD Rat d)) (y : VecD Rat d) :
    lookup L y = true ↔ y ∈ L := by
  simp only [lookup,List.any_eq_true,decide_eq_true_eq]
  exact ⟨fun ⟨_,h,e⟩ => funext e ▸ h,fun h => ⟨y,h,fun _ => rfl⟩⟩

def label (V : CutsD Rat d) (D : List (VecD Rat d)) (x : VecD Rat d) :=
  Flood.visit (adjTestD V) D.length [x] D

def roots (V : CutsD Rat d) (f : VecD Rat d → Bool) :=
  let L := domain V f
  pick (label V L) lookup L.length L

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] in
theorem member (h : RealizesD f S) (m : a ∈ domain V f) :
    S (embedPointD a) := (h a).mp (List.mem_filter.mp m).2

theorem covers (g : OnGrid (embedCutsD V) S) (h : RealizesD f S) (x) (sx : S x) :
    ∃ z ∈ domain V f, SameCellD (embedCutsD V) x (embedPointD z) := by
  obtain ⟨z,m,c⟩ := thin_sampleD V x
  exact ⟨z,List.mem_filter.mpr ⟨m,(h z).mpr (g _ _ c sx)⟩,c⟩

theorem label_spec (complete : CompleteD K) (g : OnGrid (embedCutsD V) S)
    (h : RealizesD f S) (a) (ma : a ∈ domain V f) (b) (mb : b ∈ domain V f) :
    lookup (label V (domain V f) a) b = true ↔
      SameComponentD S (embedPointD a) (embedPointD b) := by
  rw [lookup_iff,g.connected_iff_poly complete,← g.arc_iff_poly complete]
  exact visit_classD complete g _ (fun _ m => member h m) (covers g h) ma mb

theorem roots_reps (complete : CompleteD K) (g : OnGrid (embedCutsD V) S) (h : RealizesD f S) :
    Reps S (SameComponentD S) ((roots V f).map embedPointD) := by
  let R := fun x y : VecD Rat d => SameComponentD S (embedPointD x) (embedPointD y)
  have c : Classes (fun x => x ∈ domain V f) R :=
    ⟨fun _ m => (componentClasses S).refl _ (member h m),
      fun a => a.flipped,fun a b => a.trans b⟩
  have r : Reps (fun x => x ∈ domain V f) R (roots V f) :=
    pick_reps c _ _ (label_spec complete g h) _ (fun _ m => m) (by grind)
  refine ⟨?_,?_,List.pairwise_map.mpr r.distinct⟩
  · intro x m
    obtain ⟨y,v,rfl⟩ := List.mem_map.mp m
    exact member h (r.inside _ v)
  intro x sx
  obtain ⟨z,m,k⟩ := covers g h x sx
  obtain ⟨y,v,b⟩ := r.covers z m
  have l : PolyD S x (embedPointD z) := .leg (g.leg k.incident sx (member h m))
  exact ⟨_,List.mem_map.mpr ⟨y,v,rfl⟩,(l.arc.same complete).trans b⟩

theorem roots_count (complete : CompleteD K) (g : OnGrid (embedCutsD V) S) (h : RealizesD f S) :
    Components S n ↔ (roots V f).length = n := by
  have k : Components S (roots V f).length :=
    ⟨_,roots_reps complete g h,List.length_map _⟩
  exact ⟨fun v => components_unique k v,fun v => v ▸ k⟩

end Quotients
end Unified
