import CriticalLayers.GraphProjection

/-! The embedded graph has a vertex on each positive coordinate axis.
Each undirected edge consists of two straight legs meeting at the
point with two entries equal to 16. -/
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

def Base (L : Layout V J n m) (G : Net V J) (r : K) (x : VecD K (n+m+1)) :=
  x 0 = 0 ∧ ∀ e, x (L.Y e) = level G.inside r

def Skeleton (L : Layout V J n m) (G : Net V J) (r : K) (x : VecD K (n+m+1)) :=
  Base L G r x ∧ ∃ i j, Eligible G r i j ∧ x (L.X i) = 16 ∧
    (∀ k, 0 ≤ x (L.X k) ∧ x (L.X k) ≤ 16) ∧
    ∀ k, k ≠ i → k ≠ j → x (L.X k) = 0

omit [LE K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] [DecidableEq V] [DecidableEq J] in
theorem eligible_rev (ok : Eligible G r i j) : Eligible G r j i :=
  ok.elim (fun h => .inl h.symm) (fun h => .inr (active_rev h))

theorem selected_pair (n0 : 0 ≤ r) (safe : SafeMargin (Region L G) r x)
    (a : x (L.X i) = top L x) (hi : 10 < x (L.X i)-r) :
    ∃ j, Eligible G r i j ∧
      (∀ k, k ≠ i → k ≠ j → x (L.X k)+r < 6) ∧
      ∀ k, k ≠ i → k ≠ j → output L G r x k = 0 := by
  by_cases extra : ∃ j, j ≠ i ∧ 6 ≤ x (L.X j)+r
  · obtain ⟨j,ne,b⟩ := extra
    have lane := forced_gate n0 safe (Ne.symm ne) (by grind) b
    refine ⟨j,.inr lane.edge,lane.2.1,?_⟩
    intro k ki kj
    have := lane.2.1 k ki kj
    by_cases pos : 0 < output L G r x k
    · have := (positive_secondary a ki pos).2 j ne (Ne.symm kj)
      grind
    have := output_bounds L G r x k
    grind
  have low (k) (n : k ≠ i) : x (L.X k)+r < 6 := by
    have e : ¬ 6 ≤ x (L.X k)+r := fun p => extra ⟨k,n,p⟩
    grind
  by_cases more : ∃ j, j ≠ i ∧ 0 < output L G r x j
  · obtain ⟨j,ne,z⟩ := more
    have q := positive_secondary a ne z
    refine ⟨j,.inr q.1,fun k m _ => low k m,?_⟩
    intro k ki kj
    by_cases pos : 0 < output L G r x k
    · have := (positive_secondary a ki pos).2 j ne (Ne.symm kj)
      have := q.2 k ki kj
      grind
    have := output_bounds L G r x k
    grind
  refine ⟨i,.inl rfl,fun k m _ => low k m,?_⟩
  intro k ki _
  have e : ¬ 0 < output L G r x k := fun p => more ⟨k,ki,p⟩
  have := output_bounds L G r x k
  grind

theorem project_graph (n0 : 0 ≤ r) (safe : SafeMargin (Region L G) r x) :
    Skeleton L G r (project L G r x) := by
  obtain ⟨i,a,hi,b⟩ := maximum_station n0 safe
  obtain ⟨j,h,_,z⟩ := selected_pair n0 safe a hi
  unfold Skeleton Base
  simp only [project,Layout.at_anchor,Layout.at_y,Layout.at_x]
  exact ⟨⟨trivial,fun _ => trivial⟩,i,j,h,b,output_bounds L G r x,z⟩

theorem Skeleton.top_eq (gr : Skeleton L G r x) : top L x = 16 := by
  obtain ⟨_,i,_,_,m,range,_⟩ := gr
  have a : top L x ≤ 16 := peak_le (by grind) (fun k _ => (range k).2)
  have := top_ge L x i
  grind

theorem output_fixed (gr : Skeleton L G r x) (k : V) : output L G r x k = x (L.X k) := by
  have eq := gr.top_eq
  obtain ⟨_,i,j,h,_,range,zero⟩ := gr
  have u : output L G r x k ≤ x (L.X k) := by
    apply peak_le (range k).1
    intro l _
    unfold score
    split
    · have := smaller_spec (16+x (L.X k)-top L x) (4*(x (L.X k)-rest L x k l))
      grind
    exact (range k).1
  have reach (v w : V) (z : Eligible G r v w)
      (empty : ∀ k, k ≠ v → k ≠ w → x (L.X k) = 0) :
      x (L.X v) ≤ output L G r x v := by
    have l : score L G r x v w ≤ output L G r x v :=
      (peak_ge _ _).2 w (L.stations.full w)
    have b : rest L x v w ≤ 0 :=
      rest_bound (by grind) (fun _ p q => by rw [empty _ p q]; grind)
    rw [score,ite_eq_left z] at l
    have := (range v).1
    have := smaller_spec (16+x (L.X v)-top L x) (4*(x (L.X v)-rest L x v w))
    grind
  by_cases a : k=i
  · subst k; have := reach i j h zero; grind
  by_cases b : k=j
  · subst k; have := reach j i (eligible_rev h) (fun _ p q => zero _ q p); grind
  have := zero k a b
  have := output_bounds L G r x k
  grind

omit [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] in
theorem normal_fixed (gr : Skeleton L G r x) : normal L G r x = x := by
  refine L.ext gr.1.1.symm ?_ ?_
  · intro i; simp only [normal,Layout.at_x]
  intro e; simp only [normal,Layout.at_y,gr.1.2]

theorem project_fixed (gr : Skeleton L G r x) : project L G r x = x := by
  refine L.ext gr.1.1.symm ?_ ?_
  · intro i; simp only [project,Layout.at_x,output_fixed gr]
  intro e; simp only [project,Layout.at_y,gr.1.2]

end Graph
end Station
end CriticalLayers
