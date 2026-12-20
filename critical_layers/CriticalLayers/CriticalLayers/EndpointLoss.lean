import CriticalLayers.Independent
import CriticalLayers.Interiors

/-! A bridge between the two results. For one pair, two equal fields
can disagree at only one radius. With slack at the pins a discrepancy
forces a wall collision in EVERY grid realization of the field. -/
open Lean.Grind Std RN Unified
namespace CriticalLayers
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
variable {d : Nat}
open Unified.Filtration
variable {S T U : VecD K d → Prop} {W : CutsD K d} {p q x y : VecD K d}
variable {a b r s t u v e : K} {c : VecD K d → K}


def Collision (W : CutsD K d) (r : K) :=
  ∃ i, ∃ x ∈ W i, ∃ y ∈ W i, x < y ∧ (y-x)/2 = r

theorem gap_or_collision (W : CutsD K d) (h : 0 < r) :
    Collision W r ∨ ∃ a b, Gap W a b ∧ a < r ∧ r < b := by
  by_cases yes : Collision W r
  · exact .inl yes
  obtain ⟨l,u,g,k⟩ := nearby_both W h
  refine .inr ⟨l,u,⟨g.nonneg,by have := g.lt; have := k.lt; grind,?_⟩,g.lt,k.lt⟩
  intro i x mx y my lt
  rcases g.exclude i x mx y my lt with low | high
  · exact .inl low
  rcases k.exclude i x mx y my lt with low | high'
  · exact False.elim (yes ⟨i,x,mx,y,my,lt,le_antisymm low high⟩)
  exact .inr high'

theorem shift_path (f : FieldOf S c) (g : FieldOf T c) (nt : 0 ≤ t)
    (lt : t < r) (h : ArcD (SafeMargin S r) p q) :
    ArcD (SafeMargin T t) p q :=
  h.mono (fun _ m => g.closed_of_lt nt (by have := f.closed_bound (by grind) m; grind))

/-- No grid, dimension or compactness is needed for the one-bit claim. -/
theorem endpoint_loss (f : FieldOf S c) (g : FieldOf T c) (n : 0 ≤ r)
    (yes : ArcD (SafeMargin S r) p q) (no : ¬ ArcD (SafeMargin T r) p q)
    (nt : 0 ≤ t) :
    (ArcD (SafeMargin S t) p q ↔ t ≤ r) ∧ (ArcD (SafeMargin T t) p q ↔ t < r) := by
  refine ⟨⟨?_,fun l => yes.down l⟩,⟨?_,fun lt => shift_path f g nt lt yes⟩⟩
  · intro h
    by_cases le : t ≤ r
    · exact le
    exact False.elim (no (shift_path f g n (by grind) h))
  intro h
  by_cases lt : t < r
  · exact lt
  exact False.elim (no (h.down (by grind)))

theorem shared_threshold (f : FieldOf S c) (g : FieldOf T c) (pos : 0 < r)
    (yes : ArcD (SafeMargin S r) p q) (no : ¬ ArcD (SafeMargin T r) p q)
    (other : FieldOf U c) : CriticalD U p q r := by
  have low : LowerPathsD U p q r := fun _ nt lt => shift_path f other nt lt yes
  have zero := low 0 (by grind) pos
  rw [safe_zeroD] at zero
  refine ⟨zero,by grind,low,?_⟩
  intro t _ h
  by_cases le : t ≤ r
  · exact le
  exact False.elim (no (shift_path other g (by grind) (by grind) h))

theorem loss_location (complete : CompleteD K) (f : FieldOf S c) (g : FieldOf T c)
    (pos : 0 < r) (yes : ArcD (SafeMargin S r) p q) (no : ¬ ArcD (SafeMargin T r) p q)
    (other : FieldOf U c) (grid : OnGrid W U) (box : BoxBoundD U) :
    c p = r ∨ c q = r ∨ Collision W r := by
  have hp : r ≤ c p := by
    obtain ⟨γ,v,_,m,_⟩ := yes
    rw [← v]
    exact f.closed_bound (by grind) (m _ (by grind) (by grind))
  have hq : r ≤ c q := by
    obtain ⟨γ,_,v,m,_⟩ := yes
    rw [← v]
    exact f.closed_bound (by grind) (m _ (by grind) (by grind))
  by_cases ep : c p = r
  · exact .inl ep
  by_cases eq : c q = r
  · exact .inr (.inl eq)
  rcases gap_or_collision W pos with collision|⟨a,b,ab,l,k⟩
  · exact .inr (.inr collision)
  have n : 0 ≤ r := by grind
  have path : ArcD (SafeOpenD U r) p q := yes.mono
    (fun _ m => (other.limit_iff pos).mpr (f.closed_bound n m))
  have chain := independent_chain ab grid complete box l k
  have same := (chain.2.1.comp chain.2.2.1).reflects
    ((other.strict_iff complete n).mpr (by grind : r < c p))
    ((other.strict_iff complete n).mpr (by grind : r < c q)) (path.same complete)
  have strong := ((grid.strict_grid n).component_poly same).arc
  exact False.elim (no (strong.mono (fun _ m =>
    g.closed_of_lt n ((other.strict_iff complete n).mp m))))

end CriticalLayers
