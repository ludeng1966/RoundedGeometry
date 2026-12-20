import CriticalLayers.GraphShape

/-! Stage one centers the anchor and auxiliary ports. Stage two
changes horizontal coordinates within one surviving convex word. -/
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

theorem level_box (cap : r ≤ 3) (b : Bool) :
    baseLo K b ≤ level b r-r ∧ level b r+r ≤ baseHi K b := by
  unfold level
  split <;> cases b <;> simp [baseLo,baseHi,hub,home,rho] at * <;> grind

omit [DecidableEq V] [DecidableEq J] in
theorem active_window (h : active G r i j) :
    Window G.inside (G.live i j) r (level G.inside r) := by
  have := h.2
  rw [level,ite_eq_left (by grind : r ≤ rho K G.inside)]
  exact hub_window h.2

theorem normal_box (cap : r ≤ 3) (box : InBox L G.inside r x) :
    InBox L G.inside r (normal L G r x) := by
  simp only [InBox,normal,Layout.at_anchor,Layout.at_x,Layout.at_y]
  exact ⟨by grind,box.2.1,fun _ => level_box cap _⟩

theorem Base.safe (n0 : 0 ≤ r) (base : Base L G r x) (box : InBox L G.inside r x)
    (h : Eligible G r i j) (hi : 10 < x (L.X i)-r)
    (quiet : ∀ k, k ≠ i → k ≠ j → x (L.X k)+r < 6) : SafeMargin (Region L G) r x := by
  refine (erosion_iff n0).mpr ⟨box,i,hi,?_⟩
  rcases h with rfl|e
  · exact .inl (fun k p => quiet k p p)
  exact .inr ⟨j,e.1,quiet,by rw [base.2]; exact active_window e⟩

theorem graph_box (cap : r ≤ 3) (gr : Skeleton L G r x) : InBox L G.inside r x := by
  obtain ⟨base,_,_,_,_,range,_⟩ := gr
  refine ⟨by rw [base.1]; grind,fun k => by have := range k; grind,?_⟩
  intro e; rw [base.2]; exact level_box cap _

theorem graph_inside (n0 : 0 ≤ r) (cap : r ≤ 3) (gr : Skeleton L G r x) :
    SafeMargin (Region L G) r x := by
  have box := graph_box cap gr
  obtain ⟨base,i,j,h,high,_,z⟩ := gr
  exact base.safe n0 box h (by grind) (fun k p q => by rw [z k p q]; grind)

theorem first_stage (n0 : 0 ≤ r) (safe : SafeMargin (Region L G) r x)
    (s : SegmentD x (normal L G r x) y) : SafeMargin (Region L G) r y := by
  have cap := radius_cap n0 safe
  obtain ⟨box,i,hi,word⟩ := (erosion_iff n0).mp safe
  have eq (k) : y (L.X k) = x (L.X k) := by
    have h := s (L.X k)
    simp only [normal,Layout.at_x] at h
    grind
  refine (erosion_iff n0).mpr ⟨box_segment box (normal_box cap box) s,i,by rwa [eq],?_⟩
  rcases word with m|⟨j,h⟩
  · exact .inl (fun k n => by rw [eq]; exact m k n)
  refine .inr ⟨j,h.1,fun k p q => by rw [eq]; exact h.2.1 k p q,?_⟩
  have b := s (L.Y (G.port i j))
  simp only [normal,Layout.at_y] at b
  exact window_between h.2.2 (active_window h.edge) b

theorem second_stage (n0 : 0 ≤ r) (safe : SafeMargin (Region L G) r x)
    (s : SegmentD (normal L G r x) (project L G r x) y) : SafeMargin (Region L G) r y := by
  have cap := radius_cap n0 safe
  have box := box_segment (normal_box cap ((erosion_iff n0).mp safe).1)
    (graph_box cap (project_graph n0 safe)) s
  have base : Base L G r y := by
    constructor
    · have z := s 0
      simp only [normal,project,Layout.at_anchor] at z
      grind
    intro e
    have z := s (L.Y e)
    simp only [normal,project,Layout.at_y] at z
    grind
  obtain ⟨i,a,b,m⟩ := maximum_station n0 safe
  obtain ⟨j,h,low,zero⟩ := selected_pair n0 safe a b
  have between (k) := s (L.X k)
  simp only [normal,project,Layout.at_x] at between
  exact base.safe n0 box h (by have := between i; grind)
    (fun k p q => by have := between k; have := low k p q; have := zero k p q; grind)

end Graph
end Station
end CriticalLayers
