import CriticalLayers.StationErosion

/-! Polygonal paths inside a single surviving word. Endpoints may lie
on included faces. Interpolation uses coordinate bounds only. -/
open Lean.Grind Std RN Unified
namespace CriticalLayers
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
variable {d : Nat}
open Wiring
namespace Station
variable {V J : Type} {n m : Nat} [DecidableEq V] [DecidableEq J]
variable {L : Layout V J n m} {G : Net V J} {i j k : V} {e : J}
variable {x y z : VecD K (n+m+1)} {r t u : K}

theorem segment_affine {d : Nat} (a b : VecD K d) (l : 0 ≤ t) (h : t ≤ 1) :
    SegmentD a b (affineD a b t) := by
  intro i
  by_cases c : a i ≤ b i
  · exact .inl (affine_boundsD l h (by grind) c c (by grind))
  right
  exact affine_boundsD l h (by grind) (by grind) (by grind) (by grind)

theorem box_segment {inside : Bool} (a : InBox L inside r x) (b : InBox L inside r y)
    (s : SegmentD x y z) : InBox L inside r z := by
  exact ⟨by have := s 0; have := a.1; have := b.1; grind,
    fun i => by have := s (L.X i); have := a.2.1 i; have := b.2.1 i; grind,
    fun j => by have := s (L.Y j); have := a.2.2 j; have := b.2.2 j; grind⟩

theorem room_segment (a : Room L r x i) (b : Room L r y i) (s : SegmentD x y z) :
    Room L r z i := by
  intro k n
  have := s (L.X k); have := a k n; have := b k n; grind

theorem lane_segment (a : Lane L G r x i j) (b : Lane L G r y i j) (s : SegmentD x y z) :
    Lane L G r z i j := by
  refine ⟨a.1,?_,window_between a.2.2 b.2.2 (s _)⟩
  intro k p q
  have := s (L.X k); have := a.2.1 k p q; have := b.2.1 k p q; grind

theorem high_segment (a : 10 < x (L.X i)-r) (b : 10 < y (L.X i)-r)
    (s : SegmentD x y z) : 10 < z (L.X i)-r := by
  have := s (L.X i); grind

def RoomAt (L : Layout V J n m) (b : Bool) (r : K) (x : VecD K (n+m+1)) (i : V) :=
  InBox L b r x ∧ 10 < x (L.X i)-r ∧ Room L r x i

def LaneAt (L : Layout V J n m) (G : Net V J) (r : K) (x : VecD K (n+m+1)) (i j : V) :=
  InBox L G.inside r x ∧ 10 < x (L.X i)-r ∧ Lane L G r x i j

theorem room_leg (n0 : 0 ≤ r) (a : RoomAt L G.inside r x i) (b : RoomAt L G.inside r y i) :
    PolyD (SafeMargin (Region L G) r) x y := by
  apply PolyD.leg
  intro t l h
  have s := segment_affine x y l h
  exact (erosion_iff n0).mpr ⟨box_segment a.1 b.1 s,i,high_segment a.2.1 b.2.1 s,
    .inl (room_segment a.2.2 b.2.2 s)⟩

theorem lane_leg (n0 : 0 ≤ r) (a : LaneAt L G r x i j) (b : LaneAt L G r y i j) :
    PolyD (SafeMargin (Region L G) r) x y := by
  apply PolyD.leg
  intro t l h
  have s := segment_affine x y l h
  exact (erosion_iff n0).mpr ⟨box_segment a.1 b.1 s,i,high_segment a.2.1 b.2.1 s,
    .inr ⟨j,lane_segment a.2.2 b.2.2 s⟩⟩

theorem pin_room (cap : r ≤ 3) (L : Layout V J n m) (b : Bool) (i : V) :
    RoomAt L b r (pin K L b i) i := by
  unfold RoomAt InBox Room pin
  simp only [Layout.at_anchor,Layout.at_x,Layout.at_y,ite_true]
  refine ⟨⟨by grind,fun k => by split <;> grind,?_⟩,by grind,fun k ne => by grind⟩
  intro j
  cases b <;> simp [baseLo,baseHi,home] <;> grind

theorem pin_safe (n0 : 0 ≤ r) (cap : r ≤ 3) (L : Layout V J n m) (G : Net V J) (i : V) :
    SafeMargin (Region L G) r (pin K L G.inside i) := by
  obtain ⟨a,b,c⟩ := pin_room cap L G.inside i
  exact (erosion_iff n0).mpr ⟨a,i,b,.inl c⟩

theorem node_room {b : Bool} (cap : r ≤ rho K b) (L : Layout V J n m) (i : V) :
    RoomAt L b r (node K L b i) i := by
  have : r ≤ 3 := by cases b <;> simp [rho] at cap <;> grind
  unfold RoomAt InBox Room node
  simp only [Layout.at_anchor,Layout.at_x,Layout.at_y,ite_true]
  refine ⟨⟨by grind,fun k => by split <;> grind,?_⟩,by grind,fun k ne => by grind⟩
  intro j
  cases b <;> simp [baseLo,baseHi,hub,rho] at * <;> grind

theorem node_lane (h : active G r i j) (L : Layout V J n m) :
    LaneAt L G r (node K L G.inside i) i j := by
  obtain ⟨a,b,c⟩ := node_room (by have := h.2; grind : r ≤ rho K G.inside) L i
  refine ⟨a,b,h.1,fun k ne _ => c k ne,?_⟩
  simpa only [node,Layout.at_y] using (show Window G.inside (G.live i j) r (hub K G.inside)
    from hub_window h.2)

theorem bend_lane (h : active G r i j) (L : Layout V J n m) :
    LaneAt L G r (bend K L G.inside i j) i j := by
  have cap : r ≤ rho K G.inside := by have := h.2; grind
  have : r ≤ 3 := by unfold rho at cap; split at cap <;> grind
  unfold LaneAt InBox Lane bend
  simp only [Layout.at_anchor,Layout.at_x,Layout.at_y,true_or,ite_true]
  refine ⟨⟨by grind,fun k => by split <;> grind,?_⟩,by grind,h.1,
    fun k _ _ => by grind,hub_window h.2⟩
  intro _
  unfold baseLo baseHi hub
  unfold rho at cap
  cases q : G.inside <;> simp [q] at * <;> grind

theorem to_pin (n0 : 0 ≤ r) (h : active G r i j) (L : Layout V J n m) :
    PolyD (SafeMargin (Region L G) r) (node K L G.inside i) (pin K L G.inside i) := by
  have cap : r ≤ rho K G.inside := by have := h.2; grind
  have : r ≤ 3 := by unfold rho at cap; split at cap <;> grind
  exact room_leg n0 (node_room cap L i) (pin_room this L G.inside i)

omit [DecidableEq V] [DecidableEq J] [LE K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] in
theorem active_rev (h : active G r i j) : active G r j i := by
  rw [active,← Net.live_rev h.1]
  exact ⟨G.reverse i j h.1,h.2⟩

theorem edge_path (n0 : 0 ≤ r) (h : active G r i j) (L : Layout V J n m) :
    PolyD (SafeMargin (Region L G) r) (pin K L G.inside i) (pin K L G.inside j) := by
  have half (v w) (z : active G r v w) :
      PolyD (SafeMargin (Region L G) r) (pin K L G.inside v) (bend K L G.inside v w) :=
    (to_pin n0 z L).rev.join (lane_leg n0 (node_lane z L) (bend_lane z L))
  have eq : bend K L G.inside j i = bend K L G.inside i j := by simp [bend,or_comm]
  have right := half j i (active_rev h)
  rw [eq] at right
  exact (half i j h).join right.rev

theorem point_to_station (n0 : 0 ≤ r) (safe : SafeMargin (Region L G) r x) :
    ∃ i, 10 < x (L.X i)-r ∧ PolyD (SafeMargin (Region L G) r) x (pin K L G.inside i) := by
  obtain ⟨box,i,hi,room|⟨j,h⟩⟩ := (erosion_iff n0).mp safe
  · exact ⟨i,hi,room_leg n0 ⟨box,hi,room⟩ (pin_room (radius_cap n0 safe) L G.inside i)⟩
  exact ⟨i,hi,(lane_leg n0 ⟨box,hi,h⟩ (node_lane h.edge L)).join (to_pin n0 h.edge L)⟩

end Station
end CriticalLayers
