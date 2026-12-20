import ThreeAxes
open Lean.Grind Std RN Margin
namespace Wiring.Frame
open Pillar
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
variable {f : Formula} {δ e : K} {p q : Site} {x y : VecD K 3}
variable {A : Site → Prop} {ws : List Word} {σ : Bool}

def cells (f : Formula) (δ : K) : Products Site K 3 where
  lo p i := RealAxis.lower δ (format f) (first f i) (coords f p i)
  hi p i := RealAxis.upper δ (format f) (last f i) (coords f p i)
  slot p i := RealAxis.Slot δ (format f) (first f i) (last f i) (coords f p i)

def probePoint (f : Formula) (δ : K) (p : Site) : VecD K 3 :=
  fun i => RealAxis.centre δ (format f) (coords f p i)

theorem regular_grid (d : 0 < δ) (f : Formula) (ws : List Word) :
    (cells f δ).Regular (Allowed f ws) := by
  refine ⟨fun _ _ _ h => RealAxis.slot_hull h,?_,?_⟩
  · intro p a i x l u
    have v := range_iff.mpr a.1 i
    exact RealAxis.slot_inside d v.1 v.2 l u
  intro p q _ _ i x xp xq y h
  have eq : coords f p i = coords f q i := RealAxis.unique d xp.2 xq.2
  simp only [cells,eq] at h ⊢; exact h

theorem grid_thick (d : 0 < δ) (h : 2*e < δ) (f : Formula) (ws : List Word) :
    (cells f δ).Thick (Allowed f ws) e := by
  intro p _ i
  have v := RealAxis.clipped_width d (format f) (strict_ranges f i) (coords f p i)
  simp only [cells]; grind

theorem grid_step (d : 0 < δ) (a : Box f p) (b : Box f q) (u : AxisStep f p q) :
    (cells f δ).Glue p q := by
  obtain ⟨i,h,k⟩ := u
  have v := RealAxis.neighbor d (format f) (range_iff.mpr a i).1 (range_iff.mpr b i).2 h
  refine ⟨i,v.1,v.2,?_⟩
  intro j t
  simp only [cells,k j t,and_self]

theorem grid_facets (d : 0 < δ) (f : Formula) (ws : List Word) :
    (cells f δ).Facets (Allowed f ws) Facet := by
  intro p q a b h
  exact (oriented f h).imp_right (Or.imp (grid_step d a.1 b.1) (grid_step d b.1 a.1))

theorem raw_meeting (d : 0 < δ) (a : Box f p) (b : Box f q)
    (s : (cells f δ).Hull p x) (t : (cells f δ).Hull q x) : Touch p q := by
  apply (contact_iff f _ _).mp
  intro i
  have u := range_iff.mpr a i
  have v := range_iff.mpr b i
  exact RealAxis.meeting d u.1 u.2 v.1 v.2 (s i) (t i)

def Faithful (f : Formula) (ws : List Word) :=
  ∀ {p q : Site}, Allowed f ws p → Allowed f ws q → Touch p q → Walk Facet (Allowed f ws) p q

theorem old_faithful (f : Formula) : Faithful f (words f false 0) := by
  unfold Faithful; rw [old_exact]
  exact fun a b h => no_shortcuts a b h

theorem new_faithful (f : Formula) : Faithful f (words f true 0) := by
  unfold Faithful; rw [new_exact]
  exact fun a b h => filled_no_shortcuts a b h

theorem both_faithful (f : Formula) : Faithful f (parallelCopy f) := by
  unfold Faithful; rw [both_exact]
  exact fun a b h => union_no_shortcuts a b h

theorem grid_chains (d : 0 < δ) (h : Faithful f ws) :
    (cells f δ).Chains (Allowed f ws) Facet :=
  Products.chains_of_contacts (regular_grid d f ws) ((finite_box f).sub (fun _ t => t.1))
    (fun _ _ a b _ u v => h a b (raw_meeting d a.1 b.1 u v))

theorem grid_count (complete : CompleteD K) (d : 0 < δ) (he : 0 ≤ e) (h : 2*e < δ)
    (v : Faithful f ws) (σ : Bool) {n : Nat} (c : RankCount f Facet ws n) :
    Components (Erode ((cells f δ).Region (Allowed f ws)) σ e) n :=
  Products.count_transfer complete (regular_grid d f ws) (grid_facets d f ws)
    (grid_chains d v) he (grid_thick d h f ws) σ c

end Wiring.Frame
