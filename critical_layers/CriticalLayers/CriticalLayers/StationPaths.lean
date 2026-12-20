import CriticalLayers.StationLegs

/-! The open sets of persistent high coordinates carry the graph
component labels. The relay theorem quantifies over arbitrary connected
witnesses, not just the displayed polygonal paths. -/
open Lean.Grind Std RN Unified
namespace CriticalLayers
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
variable {d : Nat}
open Wiring
namespace Station
variable {V J : Type} {n m : Nat} [DecidableEq V] [DecidableEq J]
variable {L : Layout V J n m} {G : Net V J} {i j k : V} {e : J}
variable {x y z : VecD K (n+m+1)} {r t u : K}
open Margin

theorem pair_linked (n0 : 0 ≤ r) (safe : SafeMargin (Region L G) r x)
    (hi : 10 < x (L.X i)-r) (hj : 10 < x (L.X j)-r) : Linked G r i j := by
  by_cases eq : i = j
  · subst j; exact .point trivial
  exact .step trivial trivial (forced_gate n0 safe eq (by grind) (by grind)).edge

theorem colour_local (n0 : 0 ≤ r) (safe : SafeMargin (Region L G) r x) :
    ∃ e : K, 0 < e ∧ ∀ y, BallD x e y → SafeMargin (Region L G) r y →
      ∀ i j, 10 < x (L.X i)-r → 10 < y (L.X j)-r → Linked G r i j := by
  obtain ⟨k,h⟩ := forced_high n0 safe
  refine ⟨x (L.X k)-r-10,by grind,?_⟩
  intro y near sy i j a b
  exact (pair_linked n0 safe a h).join
    (pair_linked n0 sy (i:=k) (by have := near (L.X k); grind) b)

theorem no_detour (n0 : 0 ≤ r) (h : SameComponentD (SafeMargin (Region L G) r) x y)
    (a : 10 < x (L.X i)-r) (b : 10 < y (L.X j)-r) : Linked G r i j :=
  relayD (fun z k => 10 < z (L.X k)-r) (Linked G r) (fun m => m.rev) (fun m n => m.join n)
    (fun _ => forced_high n0) (fun _ => colour_local n0) h.ends.1 h.ends.2 h.colours a b

theorem linked_path (n0 : 0 ≤ r) (cap : r ≤ 3) (L : Layout V J n m) (h : Linked G r i j) :
    PolyD (SafeMargin (Region L G) r) (pin K L G.inside i) (pin K L G.inside j) := by
  induction h with
  | point _ => exact .point (pin_safe n0 cap L G _)
  | step _ _ e => exact edge_path n0 e L
  | rev _ m => exact m.rev
  | join _ _ m w => exact m.join w

theorem station_iff (complete : CompleteD K) (n0 : 0 ≤ r) (L : Layout V J n m)
    (G : Net V J) (i j : V) :
    SameComponentD (SafeMargin (Region L G) r) (pin K L G.inside i) (pin K L G.inside j) ↔
      r ≤ 3 ∧ Linked G r i j := by
  constructor
  · intro path
    have cap := radius_cap n0 path.ends.1
    exact ⟨cap,no_detour n0 path (pin_room cap L G.inside i).2.1 (pin_room cap L G.inside j).2.1⟩
  rintro ⟨cap,h⟩
  exact (linked_path n0 cap L h).arc.same complete

theorem station_arc (complete : CompleteD K) (n0 : 0 ≤ r) (L : Layout V J n m)
    (G : Net V J) (i j : V) :
    ArcD (SafeMargin (Region L G) r) (pin K L G.inside i) (pin K L G.inside j) ↔
      r ≤ 3 ∧ Linked G r i j := by
  exact ⟨fun h => (station_iff complete n0 L G i j).mp (h.same complete),
    fun h => (linked_path n0 h.1 L h.2).arc⟩

theorem station_reps (complete : CompleteD K) (n0 : 0 ≤ r) (cap : r ≤ 3)
    (L : Layout V J n m) {vs : List V}
    (h : Reps (fun _ => True) (Linked G r) vs) :
    Reps (SafeMargin (Region L G) r) (SameComponentD (SafeMargin (Region L G) r))
      (vs.map (pin K L G.inside)) := by
  constructor
  · intro x m
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp m
    exact pin_safe n0 cap L G i
  · intro x m
    obtain ⟨i,_,p⟩ := point_to_station n0 m
    obtain ⟨j,k,w⟩ := h.covers i trivial
    exact ⟨_,List.mem_map.mpr ⟨j,k,rfl⟩,(p.join (linked_path n0 cap L w)).arc.same complete⟩
  apply List.pairwise_map.mpr
  exact h.distinct.imp fun {i j} v p => v ((station_iff complete n0 L G i j).mp p).2

theorem station_count (complete : CompleteD K) (n0 : 0 ≤ r) (cap : r ≤ 3)
    (L : Layout V J n m) (G : Net V J) (k : Nat) :
    Components (SafeMargin (Region L G) r) k ↔ Count (fun _ => True) (Linked G r) k := by
  have f : FiniteOn (fun _ : V => True) := ⟨L.stations.all,fun i _ => L.stations.full i⟩
  obtain ⟨vs,h⟩ := f.enumerate (walkClasses (active G r) _)
  constructor
  · intro m
    exact ⟨vs,h,components_unique (S:=SafeMargin (Region L G) r)
      ⟨_,station_reps complete n0 cap L h,List.length_map _⟩ m⟩
  rintro ⟨ws,u,rfl⟩
  exact ⟨_,station_reps complete n0 cap L u,List.length_map _⟩

theorem above_cap (L : Layout V J n m) (G : Net V J) (gt : 3 < r) :
    Components (SafeMargin (Region L G) r) 0 := by
  refine ⟨[],⟨by simp,?_,by simp⟩,rfl⟩
  intro x m
  have := radius_cap (by grind) m
  grind

end Station
end CriticalLayers
