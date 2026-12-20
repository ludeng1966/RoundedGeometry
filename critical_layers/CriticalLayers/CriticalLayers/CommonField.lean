import CriticalLayers.PartitionReports
import CriticalLayers.ClippedCells

/-! Changing marked ends does not change the clearance. This is proved
in local coordinates for both designs, including interior gates. -/
open Lean.Grind Std RN Unified
namespace CriticalLayers
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
variable {d : Nat}
open Wiring
namespace Station
variable {V J : Type} {n m : Nat} [DecidableEq V] [DecidableEq J]
variable {L : Layout V J n m} {G : Net V J} {i j k : V} {e : J}
variable {x y z : VecD K (n+m+1)} {r t u : K}
variable {H : Net V J}

structure Shared (G H : Net V J) : Prop where
  form : G.inside = H.inside
  edges : G.arrows = H.arrows
  ports : ∀ i j, (i,j) ∈ G.arrows → G.port i j = H.port i j

omit [DecidableEq V] [DecidableEq J] in
theorem Shared.symm (a : Shared G H) : Shared H G :=
  ⟨a.form.symm,a.edges.symm,fun i j h => (a.ports i j (by rwa [a.edges])).symm⟩

theorem port_nudge (L : Layout V J n m) (x : VecD K (n+m+1))
    (p : 0 < r) (l : -r < t) (h : t < r) : BallD x r (corner L x 0 t) := by
  unfold BallD
  refine L.coords ?_ ?_ ?_
  · simp only [corner,Layout.at_anchor]; grind
  · intro i; simp only [corner,Layout.at_x]; grind
  intro e; simp only [corner,Layout.at_y]; grind

/-- Keep the horizontal vector unchanged. At a genuine two-coordinate
passage both signs of a small port displacement must still be legal. -/
theorem strict_port (m : InteriorD (Region L G) x) (ne : i ≠ j)
    (a : 6 ≤ x (L.X i)+0) (b : 6 ≤ x (L.X j)+0) :
    gateLo K G.inside < x (L.Y (G.port i j)) ∧ x (L.Y (G.port i j)) < gateHi K G.inside := by
  obtain ⟨r,p,h⟩ := m
  have pass (t : K) (l : -r < t) (k : t < r) :
      Window G.inside (G.live i j) 0 (x (L.Y (G.port i j))+t) := by
    have body := (h _ (port_nudge L x p l k)).2
    have lane := forced_pair body ne (by simp only [corner,Layout.at_x]; grind)
      (by simp only [corner,Layout.at_x]; grind)
    simpa only [corner,Layout.at_y] using lane.2.2
  have l := pass (-r/2) (by grind) (by grind)
  have k := pass (r/2) (by grind) (by grind)
  unfold Window at l k
  grind

theorem Shared.move_interior (a : Shared G H) (m : InteriorD (Region L G) x) : Region L H x := by
  obtain ⟨box,i,hi,room|⟨j,e,other,_⟩⟩ := interior_in m
  · exact ⟨by rwa [← a.form],i,hi,.inl room⟩
  by_cases low : x (L.X j)+0 < 6
  · refine ⟨by rwa [← a.form],i,hi,.inl ?_⟩
    intro k ne
    by_cases eq : k=j
    · rwa [eq]
    exact other k ne eq
  have := strict_port m (G.different _ _ e) (by grind) (by grind)
  refine ⟨by rwa [← a.form],i,hi,.inr ⟨j,by rwa [← a.edges],other,?_⟩⟩
  rw [← a.form,← a.ports _ _ e]
  unfold Window
  grind

theorem Shared.interior (a : Shared G H) (L : Layout V J n m) :
    InteriorD (Region (K:=K) L G) = InteriorD (Region L H) :=
  same_interior (fun _ => a.move_interior) (fun _ => a.symm.move_interior)

theorem Shared.common_field (a : Shared G H) (L : Layout V J n m)
    {c : VecD K (n+m+1) → K} (f : FieldOf (Region L G) c) : FieldOf (Region L H) c :=
  transfer_field f (a.interior L)

theorem Shared.hazard_closure (a : Shared G H) (L : Layout V J n m) :
    (metricD K (n+m+1)).closure (fun z => ¬Region L G z) =
    (metricD K (n+m+1)).closure (fun z => ¬Region L H z) :=
  same_bad_closure (a.interior L)

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] [DecidableEq V] [DecidableEq J] in
theorem Shared.floor_absolute (a : Shared G H) (b : G.inside = false)
    (L : Layout V J n m) :
    absolute (K:=K) L G = absolute L H := by
  funext x k
  have := a.form
  simp only [absolute,origin,originY,b,show H.inside=false by grind, Bool.false_eq_true,ite_false]

theorem Shared.floor_interior (a : Shared G H) (b : G.inside = false)
    (L : Layout V J n m) :
    InteriorD ((makeProgram L G).Region (K:=K)) = InteriorD (makeProgram L H).Region := by
  funext y
  obtain ⟨x,rfl⟩ : ∃ x, absolute L G x = y := ⟨_,abs_rel L G y⟩
  apply propext
  rw [← (physical L G).interior.map,a.floor_absolute b L,← (physical L H).interior.map,
    a.interior]

/-- The *un-eroded* safe closures agree too. A genuine difference is
approached by moving just the testing port into its strict interval. -/
theorem Shared.approx (a : Shared G H) (m : Region L G x) (p : 0 < r) :
    ∃ y, BallD x r y ∧ Region L H y := by
  by_cases ok : Region L H x
  · exact ⟨x,fun _ => by grind,ok⟩
  obtain ⟨box,i,hi,room|⟨j,e,other,w⟩⟩ := m
  · exact False.elim (ok ⟨by rwa [← a.form],i,hi,.inl room⟩)
  let k := G.port i j
  have hop :
      ∃ t, x (L.Y k)-r < t ∧ t < x (L.Y k)+r ∧
      gateLo K G.inside < t ∧ t < gateHi K G.inside := by
    have sep : gateLo K G.inside < gateHi K G.inside := by
      cases G.inside <;> simp [gateLo,gateHi] <;> grind
    change Window G.inside _ 0 (x (L.Y k)) at w
    unfold Window at w
    obtain ⟨z,hz,_,_⟩ := small p (by grind : 0 < gateHi K G.inside - gateLo K G.inside)
    by_cases l : x (L.Y k) = gateLo K G.inside
    · exact ⟨x (L.Y k)+z/2,by grind⟩
    by_cases h : x (L.Y k) = gateHi K G.inside
    · exact ⟨x (L.Y k)-z/2,by grind⟩
    exact ⟨x (L.Y k),by grind⟩
  obtain ⟨t,l,h,lo,up⟩ := hop
  let y := L.pack (x 0) (fun v => x (L.X v)) (fun j => if j=k then t else x (L.Y j))
  refine ⟨y,?_,?_,i,?_,.inr ⟨j,by rwa [← a.edges],?_,?_⟩⟩
  · unfold BallD
    refine L.coords ?_ ?_ ?_ <;> simp only [y,Layout.at_anchor,Layout.at_x,Layout.at_y]
    · grind
    · intro v; grind
    intro v; split <;> grind
  · rw [← a.form]
    unfold InBox
    simp only [y,Layout.at_anchor,Layout.at_x,Layout.at_y]
    refine ⟨box.1,box.2.1,?_⟩
    intro v
    split
    · have low : baseLo K G.inside ≤ gateLo K G.inside := by
        cases G.inside <;> simp [baseLo,gateLo] <;> grind
      have high : gateHi K G.inside ≤ baseHi K G.inside := by
        cases G.inside <;> simp [baseHi,gateHi] <;> grind
      grind
    exact box.2.2 v
  · simpa only [y,Layout.at_x] using hi
  · simpa only [y,Layout.at_x] using other
  rw [← a.form,← a.ports _ _ e]
  simp only [y,Layout.at_y,k,ite_true,Window]
  grind

theorem Shared.safe_closure (a : Shared G H) (L : Layout V J n m) :
    (metricD K (n+m+1)).closure (Region L G) = (metricD K (n+m+1)).closure (Region L H) := by
  have sub {G H : Net V J} (d : Shared G H) (x : VecD K (n+m+1))
      (h : (metricD K _).closure (Region L G) x) : (metricD K _).closure (Region L H) x := by
    apply (closure_iff _ _).mpr
    intro r p
    obtain ⟨y,m,v⟩ := (closure_iff _ _).mp h (r/2) (by grind)
    obtain ⟨z,k,w⟩ := d.approx v (by grind : 0 < r/2)
    exact ⟨z,fun i => by have := m i; have := k i; grind,w⟩
  exact funext fun x => propext ⟨sub a x,sub a.symm x⟩

end Station
end CriticalLayers
