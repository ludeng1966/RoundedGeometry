import CriticalLayers.FanPaths

/-! All three real-radius count functions. Only the original track
needs graph calculations. One-sided inclusion maps give the others. -/
open Lean.Grind Std RN Unified
namespace CriticalLayers
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
variable {d : Nat}
open Wiring Margin
namespace Station
variable {P Q J : Type} [DecidableEq P] [DecidableEq Q] [DecidableEq J]
variable {n m d : Nat} {f : P → Q} {G : Net (P ⊕ Q) J} {r : K}
open Quotients
open Classical in
noncomputable def counts (total right : Nat) (b : Bool) (mode : Mode) (r : K) : Nat :=
  match mode with
  | .closed =>
    if r < rho K b then 1 else if r = rho K b then right else if r ≤ 3 then total else 0
  | .interior => if r < rho K b then 1 else if r < 3 then total else 0
  | .limit => if r ≤ rho K b then 1 else if r ≤ 3 then total else 0

theorem rho_bounds (K : Type) [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K]
    [Field K] [OrderedRing K] (b : Bool) : 0 < rho K b ∧ rho K b < 3 := by
  unfold rho; split <;> grind

theorem Fans.raw_counts (h : Fans G f) (complete : CompleteD K)
    (p : P) (B : Deck Q m) (L : Layout (P ⊕ Q) J n d) (n0 : 0 ≤ r) :
    Components (SafeMargin (makeProgram L G).Region r) (counts n m G.inside .closed r) := by
  have := rho_bounds K G.inside
  simp only [counts]
  split
  · next lt =>
      exact (actual_count complete n0 (by grind) L G 1).mpr
        ⟨_,h.reps_lower p (f p) lt,rfl⟩
  next nl =>
    split
    · next eq =>
        subst r
        exact (actual_count complete (by grind) (by grind : rho K G.inside ≤ 3) L G m).mpr
          ⟨_,h.reps_middle K B,by simp [B.size]⟩
    next ne =>
      split
      · next cap =>
        exact (actual_count complete n0 cap L G n).mpr
          ⟨_,reps_upper (by grind : rho K G.inside < r) L.stations,L.stations.size⟩
      exact ((physical L G).margin r).counts.mp (above_cap L G (by grind))

theorem count_to_right {u : K} (lt : r < u) (b : Bool) (n m : Nat) :
    ∃ t, r < t ∧ t < u ∧ counts n m b .closed t = counts n m b .interior r := by
  have := rho_bounds K b
  have aux {v : K} (h : r < v) : ∃ t, r < t ∧ t < u ∧ t < v := by
    obtain ⟨z,hz,_,_⟩ := small (by grind : 0 < u-r) (by grind : 0 < v-r)
    exact ⟨r+z/2,by grind⟩
  by_cases k : r < rho K b
  · obtain ⟨t,l,h,s⟩ := aux k
    exact ⟨t,l,h,by simp [counts,s,k]⟩
  by_cases y : r < 3
  · obtain ⟨t,l,h,s⟩ := aux y
    exact ⟨t,l,h,by simp only [counts]; grind⟩
  obtain ⟨t,l,h,_⟩ := aux lt
  exact ⟨t,l,h,by simp only [counts]; grind⟩

theorem count_to_left {u : K} (lt : u < r) (b : Bool) (n m : Nat) :
    ∃ s, u < s ∧ s < r ∧ counts n m b .closed s = counts n m b .limit r := by
  have := rho_bounds K b
  have aux {v : K} (h : v < r) : ∃ s, u < s ∧ s < r ∧ v < s := by
    obtain ⟨z,hz,_,_⟩ := small (by grind : 0 < r-u) (by grind : 0 < r-v)
    exact ⟨r-z/2,by grind⟩
  by_cases k : r ≤ rho K b
  · obtain ⟨s,l,h,_⟩ := aux lt
    exact ⟨s,l,h,by simp [counts,k,show s < rho K b by grind]⟩
  by_cases y : r ≤ 3
  · obtain ⟨s,l,h,t⟩ := aux (by grind : rho K b < r)
    exact ⟨s,l,h,by simp only [counts]; grind⟩
  obtain ⟨s,l,h,t⟩ := aux (by grind : 3 < r)
  exact ⟨s,l,h,by simp only [counts]; grind⟩

theorem counts_from_closed {s : Nat} {S : VecD K s → Prop} {W : CutsD K s}
    (complete : CompleteD K) (grid : OnGrid W S) (box : BoxBoundD S)
    {b : Bool} (closed : ∀ t, 0 ≤ t → Components (SafeMargin S t) (counts n m b .closed t))
    (mode : Mode) (n0 : 0 ≤ r) : Components (mode.track S r) (counts n m b mode r) := by
  cases mode with
  | closed => exact closed r n0
  | interior =>
    obtain ⟨u,g⟩ := nearby_right W n0
    obtain ⟨t,l,k,eq⟩ := count_to_right g.lt b n m
    rw [← eq]
    exact (right_preserves g grid complete l k).counts.mpr (closed _ (by grind))
  | limit =>
    by_cases z : r = 0
    · subst r
      have := rho_bounds K b
      have v := closed 0 n0
      rw [safe_zeroD] at v
      simp [Mode.track,counts,this.1,show (0:K) ≤ rho K b by grind] at v ⊢
      exact v
    obtain ⟨u,_,g,_⟩ := nearby_both W (by grind : 0 < r)
    obtain ⟨s,l,k,eq⟩ := count_to_left g.lt b n m
    have := g.nonneg
    simp only [Mode.track,ite_eq_right z,← eq]
    exact (left_preserves g grid complete box l k).counts.mp (closed _ (by grind))

theorem Fans.all_radii_counts (h : Fans G f) (complete : CompleteD K)
    (p : P) (B : Deck Q m) (L : Layout (P ⊕ Q) J n d)
    (mode : Mode) (n0 : 0 ≤ r) :
    Components (mode.track (makeProgram L G).Region r) (counts n m G.inside mode r) :=
  counts_from_closed complete (program_grid _) (program_bound _)
    (fun _ => h.raw_counts complete p B L) mode n0

theorem Fans.critical_three_counts (h : Fans G f) (complete : CompleteD K)
    (p : P) (B : Deck Q m) (L : Layout (P ⊕ Q) J n d) :
    let S := (makeProgram L G).Region (K:=K)
    let u := rho K G.inside
    Components (SafeMargin (InteriorD S) u) n ∧
    Components (SafeMargin S u) m ∧ Components (SafeOpenD S u) 1 := by
  have := rho_bounds K G.inside
  have all (mode) := h.all_radii_counts complete p B L mode (by grind : 0 ≤ rho K G.inside)
  have a := all .interior
  have b := all .closed
  have c := all .limit
  simp only [Mode.track,counts] at a b c
  dsimp only
  grind

theorem Fans.computed_counts (h : Fans G f) (complete : CompleteD K)
    (p : P) (B : Deck Q m) (L : Layout (P ⊕ Q) J n d) (mode : Mode)
    {u : Rat} (pos : 0 ≤ u) :
    let D := (makeProgram L G).diagram
    (representatives D.cuts D.test mode u).length = counts n m G.inside mode (ratLineD (K:=K) u) :=
  (count_spec complete (program_grid _) (program_test _) mode pos).mp
    (h.all_radii_counts complete p B L mode ((rat_nonnegD u).mpr pos))

end Station
end CriticalLayers
