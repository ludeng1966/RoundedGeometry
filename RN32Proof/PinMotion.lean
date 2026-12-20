import RN32Proof.CriticalValue

open Lean.Grind Std
namespace RN
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
variable {d : Nat} {S : VecD K d → Prop} {p q : VecD K d}
variable {W : CutsD K d} {w : List K} {x y z : K}
variable {s t r c b : K}

/-- A fixed pin transported from the variable source to the fixed target.
The source test is available for the whole interval by strict clearance. -/
theorem pin_motionD (complete : CompleteD K) (g : OnGrid W S)
    (safe : ClearanceD S p c) (hs : 0 < s) (st : s ≤ t) (tc : t < c)
    (h : ClearIntervalD W s t) :
    ArcD (SafeMargin (InteriorD S) t) (motionD W s t p) p := by
  let u := fun v : K => s+v*(t-s)
  have within (v : K) (l : 0 ≤ v) (b : v ≤ 1) : s ≤ u v ∧ u v ≤ t :=
    affine_boundsD l b (by grind) st st (by grind)
  have align (v : K) (l : 0 ≤ v) (b : v ≤ 1) : AlignedD W (u v) t :=
    h.align hs (within v l b).1 (within v l b).2 st (by grind)
  refine ⟨fun v => motionD W (u v) t p,?_,?_,?_,?_⟩
  · exact congrArg (fun z => motionD W z t p) (show u 0 = s by unfold u; grind)
  · exact (congrArg (fun z => motionD W z t p) (show u 1 = t by unfold u; grind)).trans
      (motion_idD W t p)
  · intro v l b
    have := within v l b
    exact (align v l b).closed g.interior (by grind)
      ((safe.strict complete (by grind)).mpr (by grind))
  intro v l b ρ pos
  obtain ⟨e,he,control⟩ := (align v l b).joint p ρ pos
  obtain ⟨δ,hδ,near⟩ := line_continuousD (d:=1) (fun _ => s) (fun _ => t) v e he
  refine ⟨δ,hδ,?_⟩
  intro j a z left right
  have m : u v-e < u j ∧ u j < u v+e := near j left right 0
  have eq := h.align hs (within j a z).1 (within j a z).2 (within v l b).1 (within v l b).2
  exact control (u j) eq m.1 m.2 p (fun i => by grind)

/-- Path decisions for strict clearance are constant between cut collisions
and the two *actual* pin clearances. Other pin-to-cut events are irrelevant. -/
theorem strict_constantD (complete : CompleteD K) (g : OnGrid W S)
    (pc : ClearanceD S p c) (qb : ClearanceD S q b)
    (hs : 0 < s) (st : s ≤ t) (h : ClearIntervalD W s t)
    (noP : c < s ∨ t < c) (noQ : b < s ∨ t < b) :
    ArcD (SafeMargin (InteriorD S) s) p q ↔ ArcD (SafeMargin (InteriorD S) t) p q := by
  refine ⟨?_,fun k => k.down st⟩
  intro w
  have sp := (pc.strict complete (by grind)).mp w.ends.1
  have sq := (qb.strict complete (by grind)).mp w.ends.2
  have x := pin_motionD complete g pc hs st (by grind) h
  have y := pin_motionD complete g qb hs st (by grind) h
  have a := h.align hs (by show s ≤ s; grind) st st (by grind)
  exact (x.rev.join (w.image a.continuous (fun _ k => a.closed g.interior (by grind) k))).join y

def rawGapsD (W : CutsD K d) : List K :=
  (List.finRange d).flatMap fun i =>
    (W i).flatMap fun a => (W i).map fun b => (b-a)/2

def candidatesD [DecidableLT K] (W : CutsD K d) (c b : K) : List K :=
  0 :: c :: b :: (rawGapsD W).filter (fun x => decide (0 < x))

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] in
theorem raw_gap_memD : r ∈ rawGapsD W ↔ ∃ i, ∃ a ∈ W i, ∃ v ∈ W i, (v-a)/2 = r := by
  simp [rawGapsD]

theorem candidates_memD [DecidableLT K] : r ∈ candidatesD W c b ↔
    r = 0 ∨ r = c ∨ r = b ∨ ∃ i, ∃ a ∈ W i, ∃ v ∈ W i, a < v ∧ (v-a)/2 = r := by
  simp only [candidatesD,List.mem_cons,List.mem_filter,decide_eq_true_eq,raw_gap_memD]
  apply or_congr Iff.rfl
  apply or_congr Iff.rfl
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨⟨i,a,ha,v,hv,e⟩,p⟩
    exact ⟨i,a,ha,v,hv,by grind,e⟩
  rintro ⟨i,a,ha,v,hv,l,e⟩
  exact ⟨⟨i,a,ha,v,hv,e⟩,by grind⟩

theorem critical_candidateD [DecidableLT K] (complete : CompleteD K) (g : OnGrid W S)
    (pc : ClearanceD S p c) (qb : ClearanceD S q b) (h : CriticalD S p q r) :
    r ∈ candidatesD W c b := by
  apply Classical.byContradiction
  intro miss
  obtain ⟨e,he,gap⟩ := cut_gapD (candidatesD W c b) r
  have side (x : K) (hx : x ∈ candidatesD W c b) : x < r-e/2 ∨ r+e/2 < x := by
    have ne : x ≠ r := by rintro rfl; exact miss hx
    have := gap x hx
    grind
  have s0 := side 0 (candidates_memD.mpr (.inl rfl))
  have nn := h.nonneg
  have left : 0 < r-e/2 := by grind
  have pin := side c (candidates_memD.mpr (.inr (.inl rfl)))
  have endp := side b (candidates_memD.mpr (.inr (.inr (.inl rfl))))
  have safe : ClearIntervalD W (r-e/2) (r+e/2) :=
    fun i a ha v hv l => side _ (candidates_memD.mpr
      (.inr (.inr (.inr ⟨i,a,ha,v,hv,l,rfl⟩))))
  have eq := strict_constantD complete g pc qb left (by grind) safe pin endp
  have := (h.strict complete (by grind)).mp
    (eq.mp ((h.strict complete (by grind)).mpr (by grind)))
  grind

theorem finite_candidatesD [DecidableLT K] (complete : CompleteD K) (dim : 0 < d)
    (g : OnGrid W S) (box : BoxBoundD S) (start : ArcD S p q) :
    ∃ r c b, CriticalD S p q r ∧ ClearanceD S p c ∧ ClearanceD S q b ∧
      r ∈ candidatesD W c b := by
  obtain ⟨r,h⟩ := critical_existsD complete dim box start
  obtain ⟨c,hc⟩ := clearance_existsD complete dim box p
  obtain ⟨b,hb⟩ := clearance_existsD complete dim box q
  exact ⟨r,c,b,h,hc,hb,critical_candidateD complete g hc hb h⟩

end RN
