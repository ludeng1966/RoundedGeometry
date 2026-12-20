import RealWords
open Lean.Grind Std RN Margin
namespace Wiring.Frame
open Pillar
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
variable {f : Formula} {δ e : K} {p q : Site} {x y : VecD K 3}
variable {A : Site → Prop} {ws : List Word} {σ : Bool}

theorem old_good (f : Formula) : ∀ w ∈ words f false 0, w.Good f :=
  fun _ h => words_good (.inl rfl) h
theorem new_good (f : Formula) : ∀ w ∈ words f true 0, w.Good f :=
  fun _ h => words_good (.inl rfl) h

theorem probe_sites (f : Formula) :
    Allowed f (words f false 0) (start f) ∧ Allowed f (words f false 0) (stop f) := by
  rw [old_exact,starting,stopping]
  exact ⟨(entry_ok _).inSet,(exit_ok _).inSet⟩

theorem probe_strict (f : Formula) (p : Site) (u : p=start f ∨ p=stop f) :
    ∀ i, first f i < coords f p i ∧ coords f p i < last f i := by
  have m := tick_size f
  have t := tick_mod f
  have v := scale_mod f.n
  have b := col_bounds (first_anchor f).2.1 (j:=f.n) (by omega)
  rw [colM,root_index (first_anchor f).2.1] at b
  have l := block_mono f (i:=2) (j:=exponent f.n) (by unfold exponent; omega)
  have hh : 0 < H f := by unfold H; omega
  have s : H f < U f := by unfold U shift H; omega
  rcases u with rfl|rfl <;> apply each <;>
    simp [first,last,coords,triple,start,stop,anchorRank,rank,zInput,farL,xHi,phase,probeK] <;>
    unfold probeK at * <;> omega

theorem probe_room (d : 0 < δ) (h : 2*e < δ) (u : p=start f ∨ p=stop f) :
    (cells f δ).Room p (probePoint f δ p) e := by
  intro i
  have s := probe_strict f p u i
  have := RealAxis.clipped_center d (format f) s.1 s.2
  simp only [cells,probePoint]; grind

/-- No interpolation or combinatorial hypothesis is supplied by the
caller. The left side is an arbitrary continuous path in the eroded
track of the actual, finite emitted guard list. -/
theorem physical_truth (complete : CompleteD K) (d : 0 < δ) (he : 0 ≤ e) (h : 2*e < δ)
    (f : Formula) (σ : Bool) :
    ArcD (Erode (Physical f δ (words f false 0)) σ e)
      (probePoint f δ (start f)) (probePoint f δ (stop f)) ↔ Truth f := by
  rw [physical_grid d (old_good f)]
  have g := regular_grid d f (words f false 0)
  have a := (probe_sites f).1
  have b := (probe_sites f).2
  have m := probe_room (f:=f) d h (.inl rfl)
  have n := probe_room (f:=f) d h (.inr rfl)
  have t := Products.reach_iff complete g (grid_facets d f _) (grid_chains d (old_faithful f))
    he (grid_thick d h f _) a b (m.member g a he) (n.member g b he)
    (m.erode g a σ) (n.erode g b σ)
  exact t.2.trans (rank_truth f facetTrack)

def PhysicalCount (f : Formula) (δ : K) (ws : List Word) (σ : Bool) (e : K) :=
  Components (Erode (Physical f δ ws) σ e)

/-- The same two component counts work on both tracks and for all
sufficiently small radii, including zero. -/
theorem physical_counts (complete : CompleteD K) (d : 0 < δ) (f : Formula) :
    ∃ c b, ((Truth f ∧ c = b) ∨ (¬ Truth f ∧ c = b+1)) ∧
      ∀ σ e, 0 ≤ e → 2*e < δ →
        PhysicalCount f δ (words f false 0) σ e c ∧
        PhysicalCount f δ (words f true 0) σ e b ∧
        PhysicalCount f δ (parallelCopy f) σ e (c+b) := by
  obtain ⟨c,b,u,v,w,h⟩ := rank_counts f facetTrack
  refine ⟨c,b,h,?_⟩
  intro σ e he room
  simp only [PhysicalCount,physical_grid d (old_good f),physical_grid d (new_good f),
    physical_grid d (ws:=parallelCopy f) (f:=f) (fun _ h => parallel_good h)]
  exact ⟨grid_count complete d he room (old_faithful f) σ u,
    grid_count complete d he room (new_faithful f) σ v,
    grid_count complete d he room (both_faithful f) σ w⟩

theorem physical_parity (complete : CompleteD K) (d : 0 < δ) (he : 0 ≤ e) (h : 2*e < δ)
    {n : Nat} (c : PhysicalCount f δ (parallelCopy f) σ e n) :
    (Truth f ↔ n%2 = 0) ∧ (¬ Truth f ↔ n%2 = 1) := by
  obtain ⟨i,j,t,m⟩ := physical_counts complete d f
  have := components_unique c (m σ e he h).2.2
  rcases t with ⟨hp,k⟩|⟨hp,k⟩ <;> simp [hp] <;> omega

theorem physical_difference (complete : CompleteD K) (d : 0 < δ) (he : 0 ≤ e) (h : 2*e < δ)
    {c b : Nat} (u : PhysicalCount f δ (words f false 0) σ e c)
    (v : PhysicalCount f δ (words f true 0) σ e b) :
    (Truth f ↔ c = b) ∧ (¬ Truth f ↔ c = b+1) := by
  obtain ⟨i,j,t,m⟩ := physical_counts complete d f
  have := components_unique u (m σ e he h).1
  have := components_unique v (m σ e he h).2.1
  rcases t with ⟨hp,k⟩|⟨hp,k⟩ <;> simp [hp] <;> omega

end Wiring.Frame
