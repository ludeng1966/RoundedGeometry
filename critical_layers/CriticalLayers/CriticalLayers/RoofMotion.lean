import CriticalLayers.RoofRegion
import CriticalLayers.Homotopy
import CriticalLayers.RegularDecoder

/-! A single vertical clamping homotopy works in the original and
in the two-face example, including r=3 and open top faces. -/
open Lean.Grind Std RN Unified
namespace CriticalLayers
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
variable {d : Nat}
open Wiring
namespace Station
namespace Roof
variable {V : Type} {n : Nat} [DecidableEq V]
variable {L : Layout V (Fin 1) n 1} {G H : Net V (Fin 1)} {i j k : V}
variable {x y z : VecD K (n+1+1)} {r t u : K} {b b' : V → Bool}

open Unified.Filtration

open Classical in
noncomputable def lower (L : Layout V (Fin 1) n 1) (x : VecD K (n+1+1)) :=
  L.pack (x 0) (fun i => x (L.X i)) (fun j => if x (L.Y j) ≤ 5 then x (L.Y j) else 5)

def Core (L : Layout V (Fin 1) n 1) (G : Net V (Fin 1)) (r : K)
    (x : VecD K (n+1+1)) := SafeMargin (Region L G) r x ∧ x (L.Y 0) ≤ 5

theorem lower_continuous (L : Layout V (Fin 1) n 1) : ContinuousD (lower (K:=K) L) := by
  intro x e pos
  refine ⟨e,pos,?_⟩
  intro y near
  unfold BallD
  refine L.coords (near 0) ?_ ?_
  · intro i; simp only [lower,Layout.at_x]; exact near _
  intro j
  have := near (L.Y j)
  simp only [lower,Layout.at_y]
  split <;> split <;> grind

omit [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] in
theorem lower_fix (h : x (L.Y 0) ≤ 5) : lower L x = x := by
  refine L.ext rfl ?_ ?_
  · intro i; simp [lower]
  intro j
  rw [show j = 0 by omega]
  simp [lower,h]

theorem below (x : VecD K (n+1+1)) (L : Layout V (Fin 1) n 1) :
    lower L x (L.Y 0) ≤ 5 := by simp only [lower,Layout.at_y]; split <;> grind

theorem stay (floor : G.inside = false) (n0 : 0 ≤ r)
    (h : SafeMargin (Region L G) r x) (a : SegmentD x (lower L x) y) :
    SafeMargin (Region L G) r y := by
  have cap := radius_cap n0 h
  have eq (i) : y (L.X i) = x (L.X i) := by
    have := a (L.X i)
    simp only [lower,Layout.at_x] at this
    grind
  by_cases low : x (L.Y 0) ≤ 5
  · rw [lower_fix low] at a
    have e : y = x := funext fun i => by have := a i; grind
    rwa [e]
  obtain ⟨box,i,hi,z⟩ := (erosion_iff n0).mp h
  have norm : InBox L G.inside r (lower L x) := by
    refine ⟨box.1,?_,?_⟩
    · intro k; simp only [lower,Layout.at_x]; exact box.2.1 _
    intro k
    rw [show k = 0 by omega]
    simp [lower,low,floor,baseLo,baseHi]; grind
  refine (erosion_iff n0).mpr ⟨box_segment box norm a,i,by rwa [eq],?_⟩
  rcases z with room|⟨j,lane⟩
  · exact .inl (fun k ne => by rw [eq]; exact room k ne)
  have w := lane.2.2
  rw [show G.port i j = 0 by omega] at w
  simp [Window,gateHi,floor] at w
  grind

theorem sub (n0 : 0 ≤ r) (x : VecD K (n+1+1)) (h : SafeMargin (Space L G b) r x) :
    SafeMargin (Region L G) r x := ((window n0).mp h).1

theorem in_roof (n0 : 0 ≤ r) (h : Core L G r x) : SafeMargin (Space L G b) r x := by
  have cap := radius_cap n0 h.1
  have := h.2
  exact (window n0).mpr ⟨h.1,by grind,by grind⟩

theorem roof_stay (floor : G.inside = false) (n0 : 0 ≤ r)
    (h : SafeMargin (Space L G b) r x) (a : SegmentD x (lower L x) y) :
    SafeMargin (Space L G b) r y := by
  obtain ⟨safe,upper,extra⟩ := (window n0).mp h
  have z := a (L.Y 0)
  have := below x L
  have cap := radius_cap n0 safe
  refine (window n0).mpr ⟨stay floor n0 safe a,by grind,?_⟩
  intro eq i hi
  have c := a (L.X i)
  simp only [lower,Layout.at_x] at c
  exact extra (by grind) i (by grind)

theorem common (floor : G.inside = false) (n0 : 0 ≤ r)
    (L : Layout V (Fin 1) n 1) (b : V → Bool) :
    Strong 0 1 (SafeMargin (Region L G) r) (Core L G r) (twoLegs id (lower L)) ∧
    Strong 0 1 (SafeMargin (Space L G b) r) (Core L G r) (twoLegs id (lower L)) := by
  have cont : ContinuousD (id : VecD K (n+1+1) → _) := fun _ e p => ⟨e,p,fun _ h => h⟩
  have last (x) (h : SafeMargin (Region L G) r x) : Core L G r (lower L x) := by
    refine ⟨stay floor n0 h ?_,below x L⟩
    intro i
    by_cases m : x i ≤ lower L x i <;> grind
  have first (S : VecD K (n+1+1) → Prop) (x) (h : S x) (t : K) :
      S (affineD x (id x) t) := by
    rw [show affineD x (id x) t = x by funext i; simp [affineD]; grind]
    exact h
  constructor
  · exact two_leg_retraction cont (lower_continuous L) (fun _ h => h.1) last
      (fun _ h => ⟨rfl,lower_fix h.2⟩) (fun x h t _ _ => first _ x h t)
      (fun _ h _ l k => stay floor n0 h (segment_affine _ _ l k))
  exact two_leg_retraction cont (lower_continuous L) (fun _ => in_roof n0)
    (fun x h => last x (sub n0 x h)) (fun _ h => ⟨rfl,lower_fix h.2⟩)
    (fun x h t _ _ => first _ x h t)
    (fun _ h _ l k => roof_stay floor n0 h (segment_affine _ _ l k))

theorem preserved (complete : CompleteD K) (floor : G.inside = false) (n0 : 0 ≤ r)
    (L : Layout V (Fin 1) n 1) (b : V → Bool) :
    Preserves (SafeMargin (Region L G) r) (SafeMargin (Space L G b) r) := by
  obtain ⟨a,c⟩ := common floor n0 L b
  exact (a.equivalence c (sub n0)).preserves complete

theorem paths (floor : G.inside = false) (n0 : 0 ≤ r)
    (hp : SafeMargin (Space L G b) r x) (hq : SafeMargin (Space L G b) r y) :
    ArcD (SafeMargin (Space L G b) r) x y ↔ ArcD (SafeMargin (Region L G) r) x y := by
  obtain ⟨a,c⟩ := common floor n0 L b
  exact (c.arc_iff hp hq).trans (a.arc_iff (sub n0 _ hp) (sub n0 _ hq)).symm

end Roof
end Station
end CriticalLayers
