import CriticalLayers.FiniteMax
import CriticalLayers.StationPaths

/-! A division-free projection onto the embedded graph. Every possible
lane competes by subtracting the largest remaining coordinate. -/
open Lean.Grind Std RN Unified
namespace CriticalLayers
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
variable {d : Nat}
open Wiring
namespace Station
variable {V J : Type} {n m : Nat} [DecidableEq V] [DecidableEq J]
variable {L : Layout V J n m} {G : Net V J} {i j k : V} {e : J}
variable {x y z : VecD K (n+m+1)} {r t u : K}
namespace Graph

def Eligible (G : Net V J) (r : K) (i j : V) := i = j ∨ active G r i j

noncomputable def top (L : Layout V J n m) (x : VecD K (n+m+1)) :=
  peak L.stations.all (fun i => x (L.X i))

noncomputable def rest (L : Layout V J n m) (x : VecD K (n+m+1)) (i j : V) :=
  peak L.stations.all (fun k => if k=i ∨ k=j then 0 else x (L.X k))

open Classical in
noncomputable def score (L : Layout V J n m) (G : Net V J) (r : K)
    (x : VecD K (n+m+1)) (i j : V) :=
  if Eligible G r i j then smaller (16+x (L.X i)-top L x)
    (4*(x (L.X i)-rest L x i j)) else 0

noncomputable def output (L : Layout V J n m) (G : Net V J) (r : K)
    (x : VecD K (n+m+1)) (i : V) :=
  peak L.stations.all (score L G r x i)

open Classical in
noncomputable def level (inside : Bool) (r : K) :=
  if r ≤ rho K inside then hub K inside else home K inside

noncomputable def normal (L : Layout V J n m) (G : Net V J) (r : K) (x : VecD K (n+m+1)) :=
  L.pack 0 (fun i => x (L.X i)) (fun _ => level G.inside r)

noncomputable def project (L : Layout V J n m) (G : Net V J) (r : K) (x : VecD K (n+m+1)) :=
  L.pack 0 (output L G r x) (fun _ => level G.inside r)

theorem top_ge (L : Layout V J n m) (x : VecD K (n+m+1)) (i : V) :
    x (L.X i) ≤ top L x := (peak_ge L.stations.all (fun k => x (L.X k))).2 i (L.stations.full i)

theorem rest_ge (x : VecD K (n+m+1)) (L : Layout V J n m) (p : k ≠ i) (q : k ≠ j) :
    x (L.X k) ≤ rest L x i j := by
  have z := (peak_ge L.stations.all
    (fun v => if v=i ∨ v=j then (0:K) else x (L.X v))).2 k (L.stations.full k)
  rw [ite_eq_right (show ¬(k=i ∨ k=j) by grind)] at z
  exact z

theorem rest_bound (h : 0 ≤ u) (m : ∀ k, k ≠ i → k ≠ j → x (L.X k) ≤ u) :
    rest L x i j ≤ u := by
  apply peak_le h
  intro k _
  split
  · exact h
  exact m k (by grind) (by grind)

theorem output_bounds (L : Layout V J n m) (G : Net V J) (r : K)
    (x : VecD K (n+m+1)) (i : V) : 0 ≤ output L G r x i ∧ output L G r x i ≤ 16 := by
  refine ⟨(peak_ge _ _).1,peak_le (by grind) ?_⟩
  intro j _
  unfold score
  split
  · have := top_ge L x i
    have := smaller_spec (16+x (L.X i)-top L x) (4*(x (L.X i)-rest L x i j))
    grind
  grind

/-- A positive secondary output forces a real edge to any maximal
coordinate and strictly dominates all third coordinates. -/
theorem positive_secondary (high : x (L.X i) = top L x) (ne : j ≠ i)
    (pos : 0 < output L G r x j) :
    active G r i j ∧ ∀ k, k ≠ i → k ≠ j → x (L.X k) < x (L.X j) := by
  obtain ⟨v,_,eq⟩ := peak_pick pos
  have val : 0 < score L G r x j v := by rw [eq]; exact pos
  unfold score at val
  split at val
  next ok =>
    have := smaller_spec (16+x (L.X j)-top L x) (4*(x (L.X j)-rest L x j v))
    have h : rest L x j v < x (L.X j) := by grind
    have w : i = v := by
      by_cases z : i = v
      · exact z
      have := rest_ge x L (Ne.symm ne) z
      have := top_ge L x j
      grind
    subst v
    exact ⟨active_rev (ok.resolve_left ne),fun k m n => by have := rest_ge x L n m; grind⟩
  grind

theorem high_output (n0 : 0 ≤ r) (safe : SafeMargin (Region L G) r x)
    (high : x (L.X i) = top L x) (a : 10 < x (L.X i)-r) :
    output L G r x i = 16 := by
  have cap := radius_cap n0 safe
  have pair : ∃ j, Eligible G r i j ∧ rest L x i j ≤ 6-r := by
    by_cases extra : ∃ j, j ≠ i ∧ 6 ≤ x (L.X j)+r
    · obtain ⟨j,ne,b⟩ := extra
      have lane := forced_gate n0 safe (Ne.symm ne) (by grind) b
      exact ⟨j,.inr lane.edge,rest_bound (by grind) (fun k p q => by have := lane.2.1 k p q; grind)⟩
    exact ⟨i,.inl rfl,rest_bound (by grind) (fun k p _ => by
      have no : ¬ 6 ≤ x (L.X k)+r := fun e => extra ⟨k,p,e⟩
      grind)⟩
  obtain ⟨j,ok,b⟩ := pair
  have low : score L G r x i j ≤ output L G r x i :=
    (peak_ge _ _).2 j (L.stations.full j)
  rw [score,ite_eq_left ok] at low
  have := smaller_spec (16+x (L.X i)-top L x) (4*(x (L.X i)-rest L x i j))
  have := output_bounds L G r x i
  grind

theorem maximum_station (n0 : 0 ≤ r) (safe : SafeMargin (Region L G) r x) :
    ∃ i, x (L.X i) = top L x ∧ 10 < x (L.X i)-r ∧ output L G r x i = 16 := by
  obtain ⟨j,h⟩ := forced_high n0 safe
  have := top_ge L x j
  have pos : 0 < top L x := by grind
  obtain ⟨i,_,p⟩ := peak_pick pos
  change x (L.X i) = top L x at p
  exact ⟨i,p,by grind,high_output n0 safe p (by grind)⟩

theorem projection_lipschitz {δ : K} (G : Net V J) (L : Layout V J n m) (r : K)
    (p : 0 ≤ δ) (near : ClosedBallD x δ y) :
    ClosedBallD (project L G r x) (8*δ) (project L G r y) := by
  have mt : Near (top L x) (top L y) δ := near_peak p (fun k => near (L.X k))
  have mr (i j) : Near (rest L x i j) (rest L y i j) δ := by
    apply near_peak p
    intro k; split
    · unfold Near; grind
    exact near (L.X k)
  have ms (i j) : Near (score L G r x i j) (score L G r y i j) (8*δ) := by
    unfold score
    split
    · have := near (L.X i)
      have m := mr i j
      unfold Near at mt m
      exact near_smaller (by unfold Near; grind) (by unfold Near; grind)
    unfold Near; grind
  unfold ClosedBallD
  refine L.coords ?_ ?_ ?_
  · simp only [project,Layout.at_anchor]; grind
  · intro i
    simp only [project,Layout.at_x]
    exact near_peak (by grind) (ms i)
  intro e
  simp only [project,Layout.at_y]; grind

end Graph
end Station
end CriticalLayers
