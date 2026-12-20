/-! Shared path geometry and order completeness for both developments. -/
namespace RN
-- Neighbourhood filters without a dependency on an external topology library.
structure Space (X : Type) where
  nh : X → (X → Prop) → Prop
  all : ∀ x, nh x (fun _ => True)
  inter : ∀ x U V, nh x U → nh x V → nh x (fun y => U y ∧ V y)
  centre : ∀ x U, nh x U → U x

namespace Space
variable {X : Type} (T : Space X)
def closure (A : X → Prop) (x : X) := ∀ U, T.nh x U → ∃ y, U y ∧ A y
def localColor (S : X → Prop) (f : X → Nat) :=
  ∀ x, S x → ∃ U, T.nh x U ∧ ∀ y, U y → S y → f y = f x
def component (S : X → Prop) (x y : X) :=
  ∀ f, T.localColor S f → f x = f y
end Space
open Lean.Grind Std
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K]
variable {d : Nat}
abbrev VecD (K : Type) (d : Nat) := Fin d → K
def BallD (x : VecD K d) (r : K) (y : VecD K d) :=
  ∀ i, x i - r < y i ∧ y i < x i + r
def InteriorD (S : VecD K d → Prop) (x : VecD K d) :=
  ∃ r : K, 0 < r ∧ ∀ y, BallD x r y → S y

theorem finite_radius (r : VecD K d) (h : ∀ i, 0 < r i) :
    ∃ e : K, 0 < e ∧ ∀ i, e ≤ r i := by
  have step (n : Nat) : ∃ e : K, 0 < e ∧ ∀ i : Fin d, i.val < n → e ≤ r i := by
    induction n with
    | zero => exact ⟨1,by grind,by intros; omega⟩
    | succ n ih =>
      obtain ⟨e,he,u⟩ := ih
      by_cases t : n < d
      · let j : Fin d := ⟨n,t⟩
        by_cases b : e ≤ r j
        · refine ⟨e,he,?_⟩
          intro i hi
          by_cases a : i = j
          · exact a ▸ b
          · exact u i (by by_cases t' : i.val = n; exact False.elim (a (Fin.ext t')); omega)
        · refine ⟨r j,h j,?_⟩
          intro i hi
          by_cases a : i = j
          · grind
          · have := u i (by by_cases t' : i.val = n; exact False.elim (a (Fin.ext t')); omega)
            grind
      · exact ⟨e,he,fun i _ => u i (by omega)⟩
  obtain ⟨e,a,b⟩ := step d
  exact ⟨e,a,fun i => b i i.isLt⟩

def metricD (K : Type) [Field K] [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K]
    [OrderedRing K] (d : Nat) : Space (VecD K d) where
  nh x U := InteriorD U x
  all _ := ⟨1,by grind,fun _ _ => trivial⟩
  inter _ _ _ := by
    rintro ⟨r,a,b⟩ ⟨s,c,e⟩
    by_cases t : r ≤ s
    · exact ⟨r,a,fun y h => ⟨b y h,e y (fun i => by have := h i; grind)⟩⟩
    · exact ⟨s,c,fun y h => ⟨b y (fun i => by have := h i; grind),e y h⟩⟩
  centre x _ := by rintro ⟨r,h,u⟩; exact u x (fun i => by grind)

def CompleteD (K : Type) [LE K] :=
  ∀ A : K → Prop, (∃ x, A x) → (∃ b, ∀ x, A x → x ≤ b) →
    ∃ c, (∀ x, A x → x ≤ c) ∧ ∀ b, (∀ x, A x → x ≤ b) → c ≤ b

theorem unit_constantD (complete : CompleteD K) (f : K → Nat)
    (loc : ∀ t, 0 ≤ t → t ≤ 1 → ∃ e, 0 < e ∧ ∀ u, 0 ≤ u → u ≤ 1 →
      t-e < u → u < t+e → f u = f t) : f 0 = f 1 := by
  let A := fun t : K => 0 ≤ t ∧ t ≤ 1 ∧ f t = f 0
  have zero : A 0 := ⟨by grind,by grind,rfl⟩
  obtain ⟨c,ub,least⟩ := complete A ⟨0,zero⟩ ⟨1,fun _ a => a.2.1⟩
  have lower := ub 0 zero
  have upper := least 1 (fun _ a => a.2.1)
  obtain ⟨e,he,g⟩ := loc c lower upper
  have same : f c = f 0 := by
    apply Classical.byContradiction
    intro neq
    have h := least (c-e) (by
      intro x hx
      have := ub x hx
      by_cases t : c-e < x
      · have := g x hx.1 hx.2.1 t (by grind)
        exact False.elim (neq (this.symm.trans hx.2.2))
      · grind)
    grind
  by_cases v : 1 < c+e
  · exact same.symm.trans (g 1 (by grind) (by grind) (by grind) v).symm
  have := ub (c+e/2) ⟨by grind,by grind,(g _ (by grind) (by grind) (by grind) (by grind)).trans same⟩
  grind

def affineD (x y : VecD K d) (t : K) : VecD K d := fun i => x i + t*(y i-x i)
omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] in
theorem subMulD (x y z : K) : (x-y)*z = x*z-y*z := by grind
omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] in
theorem mulSubD (x y z : K) : x*(y-z) = x*y-x*z := by grind
theorem line_continuousD (x y : VecD K d) (t r : K) (hr : 0 < r) :
    ∃ e : K, 0 < e ∧ ∀ u, t-e < u → u < t+e → BallD (affineD x y t) r (affineD x y u) := by
  have one (v : K) : ∃ e : K, 0 < e ∧ ∀ u, t-e < u → u < t+e →
      t*v-r < u*v ∧ u*v < t*v+r := by
    have aux (w : K) (hw : 0 < w) (h : v = w ∨ v = -w) :
        ∃ e : K, 0 < e ∧ ∀ u, t-e < u → u < t+e → t*v-r < u*v ∧ u*v < t*v+r := by
      let e := r*w⁻¹
      have inv : 0 < w⁻¹ := Field.IsOrdered.inv_pos_iff.mpr hw
      refine ⟨e,OrderedRing.mul_pos hr inv,?_⟩
      intro u a b
      have m := (Field.IsOrdered.lt_mul_inv_iff_mul_lt (t-u) r hw).mp (by change t-u < e; grind)
      have n := (Field.IsOrdered.lt_mul_inv_iff_mul_lt (u-t) r hw).mp (by change u-t < e; grind)
      rw [subMulD] at m n
      rcases h with h|h
      · rw [h]; grind
      · rw [h,Ring.mul_neg,Ring.mul_neg]; grind
    by_cases a : 0 < v
    · exact aux v a (.inl rfl)
    by_cases b : v < 0
    · exact aux (-v) (by grind) (.inr (by grind))
    exact ⟨1,by grind,by intro u _ _; rw [show v = 0 by grind]; grind⟩
  let E := fun i => Classical.choose (one (y i-x i))
  have H (i) := Classical.choose_spec (one (y i-x i))
  obtain ⟨e,he,g⟩ := finite_radius E (fun i => (H i).1)
  refine ⟨e,he,?_⟩
  intro u a b i
  have z : ∀ u, t-E i < u → u < t+E i →
      t*(y i-x i)-r < u*(y i-x i) ∧ u*(y i-x i) < t*(y i-x i)+r := (H i).2
  have := g i
  have := z u (by grind) (by grind)
  unfold affineD; grind

inductive PolyD (S : VecD K d → Prop) : VecD K d → VecD K d → Prop where
  | leg {x y} : (∀ t : K, 0 ≤ t → t ≤ 1 → S (affineD x y t)) → PolyD S x y
  | rev {x y} : PolyD S x y → PolyD S y x
  | join {x y z} : PolyD S x y → PolyD S y z → PolyD S x z

omit [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] in
theorem path_monoD {S T : VecD K d → Prop} (sub : ∀ z, S z → T z) {x y}
    (p : PolyD S x y) : PolyD T x y := by
  induction p with
  | leg h => exact .leg (fun t a b => sub _ (h t a b))
  | rev _ h => exact h.rev
  | join _ _ h g => exact h.join g

end RN
