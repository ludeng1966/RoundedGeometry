import Unified.LocalScale
import Unified.Rails

/-!
The same rank counts work for every allowed shift, both erosions and
every radius in the new window. This also transfers the probe decision
to the physical program. No estimate of the cost of evaluation is used.
-/
open Lean.Grind Std
namespace Unified
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
open RN Wiring Wiring.Frame Margin
namespace Rails
variable {f : Formula} {t : Nat} {e : K}

theorem broad_truth (complete : CompleteD K) (he : 0 ≤ e) (h : 2*e < step K f t) (σ : Bool) :
    ArcD (Erode (ShiftedPhysical f K t (words f false 0)) σ e)
      (ShiftedProbe f K t (start f)) (ShiftedProbe f K t (stop f)) ↔ Truth f := by
  have d := delta_pos K f t
  rw [shift_physical,shift_probe,shift_probe,physical_grid d (old_good f)]
  have g := regular_grid d f (words f false 0)
  obtain ⟨a,b⟩ := probe_sites f
  have m := probe_width h he (p:=start f) (.inl rfl)
  have n := probe_width h he (p:=stop f) (.inr rfl)
  have v := Products.reach_iff complete g (grid_facets d f _) (grid_chains d (old_faithful f))
    he (channel_width f t _ h) a b (m.member g a he) (n.member g b he)
    (m.erode g a σ) (n.erode g b σ)
  exact v.2.trans (rank_truth f facetTrack)

theorem broad_count (complete : CompleteD K) (he : 0 ≤ e) (h : 2*e < step K f t)
    {ws : List Word} (good : ∀ w ∈ ws, Word.Good f w) (v : Faithful f ws) (σ : Bool)
    {n : Nat} (c : RankCount f Facet ws n) :
    Components (Erode (ShiftedPhysical f K t ws) σ e) n := by
  have d := delta_pos K f t
  rw [shift_physical,physical_grid d good]
  exact Products.count_transfer complete (regular_grid d f ws) (grid_facets d f ws)
    (grid_chains d v) he (channel_width f t ws h) σ c

theorem broad_counts (complete : CompleteD K) (f : Formula) :
    ∃ c b : Nat, ((Truth f ∧ c=b) ∨ (¬ Truth f ∧ c=b+1)) ∧
    ∀ (t : Nat) (σ : Bool) (e : K), 0 ≤ e → 2*e < step K f t →
      Components (Erode (ShiftedPhysical f K t (words f false 0)) σ e) c ∧
      Components (Erode (ShiftedPhysical f K t (words f true 0)) σ e) b ∧
      Components (Erode (ShiftedPhysical f K t (parallelCopy f)) σ e) (c+b) := by
  obtain ⟨c,b,u,v,w,r⟩ := rank_counts f facetTrack
  refine ⟨c,b,r,fun t σ e he h => ?_⟩
  exact ⟨broad_count complete he h (old_good f) (old_faithful f) σ u,
    broad_count complete he h (new_good f) (new_faithful f) σ v,
    broad_count complete he h (fun _ z => parallel_good z) (both_faithful f) σ w⟩

theorem broad_result (complete : CompleteD K) (he : 0 ≤ e) (h : 2*e < step K f t) :
    Result f t e := by
  obtain ⟨c,b,r,m⟩ := broad_counts complete f
  refine ⟨c,b,r,fun σ => ?_⟩
  obtain ⟨one,two,both⟩ := m t σ e he h
  refine ⟨broad_truth complete he h σ,one,two,both,?_⟩
  intro n hn
  have := components_unique hn both
  rcases r with ⟨p,g⟩ | ⟨p,g⟩ <;> simp [p] <;> omega

/-- Compared to denomExp f + z, the guaranteed exponent shift is
smaller by prec f + 10. The same choice works for all radii up to E. -/
theorem uniform_window (complete : CompleteD K) (E : K) :
    ∃ z : Nat, ∀ f : Formula,
      prec f + 1 + z ≤ 35*f.n+16*f.m+175+z ∧
      prec f + 1 + z + baseExp f = denomExp f + z ∧
      ∀ e : K, 0 ≤ e → e ≤ E →
        Result f (prec f+1+z) e ∧ (reportsD (solve f (prec f+1+z)) e ↔ Truth f) := by
  obtain ⟨z,h⟩ := beyond complete E
  refine ⟨z,fun f => ⟨by have := (format_size f).1; omega,by unfold baseExp denomExp; omega,?_⟩⟩
  intro e he b
  have wide : 2*e < step K f (prec f+1+z) := by rw [scale_clear]; grind
  refine ⟨broad_result complete he wide,?_⟩
  rw [← (answer complete f _).spectrum,and_iff_right he]
  exact broad_truth complete he wide false

end Rails
end Unified
