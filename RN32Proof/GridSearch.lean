import RN32Proof.Flood
import RN32Proof.ComputeCandidates

open Lean.Grind Std
namespace RN
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
variable {d : Nat} {S : VecD K d → Prop} {p q : VecD K d}
variable {V : CutsD Rat d} {a b : VecD Rat d} {f : VecD Rat d → Bool} {u v : Rat}

/-- Test every incident face, including faces of codimension greater than one. -/
def faceTestD (V : CutsD Rat d) (a b : VecD Rat d) :=
  (List.finRange d).all fun i => (V i).all fun z =>
    decide ((b i ≤ z → a i ≤ z) ∧ (z ≤ b i → z ≤ a i))

def adjTestD (V : CutsD Rat d) (a b : VecD Rat d) := faceTestD V a b || faceTestD V b a

theorem face_testD (V : CutsD Rat d) (a b : VecD Rat d) :
    faceTestD V a b = true ↔
    IncidentD (embedCutsD (K:=K) V) (embedPointD a) (embedPointD b) := by
  simp only [faceTestD,List.all_eq_true,List.mem_finRange,true_implies,decide_eq_true_eq,
    IncidentD,IncidentBand,embedCutsD,embedPointD,List.mem_map]
  constructor
  · rintro k i _ ⟨w,hw,rfl⟩
    simp only [rationalLineD.order]
    exact k i w hw
  intro h i w hw
  have c := h i _ ⟨w,hw,rfl⟩
  simpa only [rationalLineD.order] using c

theorem adjacent_legD (g : OnGrid (embedCutsD V) S) (a b : VecD Rat d)
    (ha : S (embedPointD a)) (hb : S (embedPointD b)) (e : adjTestD V a b = true) :
    PolyD S (embedPointD a) (embedPointD b) := by
  rcases Bool.or_eq_true_iff.mp e with x|y
  · exact .leg (g.leg ((face_testD _ _ _).mp x) ha hb)
  exact .rev (.leg (g.leg ((face_testD _ _ _).mp y) hb ha))

def safeNodesD (V : CutsD Rat d) (f : VecD Rat d → Bool) (a b : VecD Rat d) :=
  (a::b::thinPointsD V).filter f

def pathSearchD (V : CutsD Rat d) (f : VecD Rat d → Bool) (a b : VecD Rat d) :=
  let nodes := safeNodesD V f a b
  let seen := Flood.visit (adjTestD V) nodes.length [a] nodes
  f a && f b && seen.any (fun z => decide (∀ i, z i = b i))

/-- A single saturation classifies every node in the sample set. This
is shared by a pair query and enumeration of component representatives.
The covering list may contain extra pins and repeated elements. -/
theorem visit_classD (complete : CompleteD K) (g : OnGrid (embedCutsD V) S)
    (nodes : List (VecD Rat d)) (mem : ∀ z ∈ nodes, S (embedPointD z))
    (total : ∀ x, S x → ∃ z ∈ nodes, SameCellD (embedCutsD V) x (embedPointD z))
    (ma : a ∈ nodes) (mb : b ∈ nodes) :
    b ∈ Flood.visit (adjTestD V) nodes.length [a] nodes ↔
      ArcD S (embedPointD a) (embedPointD b) := by
  let seen := Flood.visit (adjTestD V) nodes.length [a] nodes
  have ha := mem a ma
  have hb := mem b mb
  obtain ⟨sound,start,closure⟩ := Flood.visit_spec (adjTestD V)
    (fun x => PolyD S (embedPointD a) (embedPointD x)) nodes.length [a] nodes (by omega)
    (by intro u hu; rw [List.mem_singleton.mp hu]; exact .point ha)
    (fun v pv u hu e => pv.join (adjacent_legD g _ _ (endsMargin pv).2 (mem u hu) e))
  refine ⟨fun m => (sound b m).arc,?_⟩
  intro w
  have link : a ∈ seen ↔ b ∈ seen := by
    apply relayD (fun x u => u ∈ nodes ∧ SameCellD (embedCutsD V) x (embedPointD u))
      (fun z t => z ∈ seen ↔ t ∈ seen) (fun m => m.symm) (fun m n => m.trans n)
      total _ ha hb (w.same complete).colours ⟨ma,SameCellD.refl _ _⟩ ⟨mb,SameCellD.refl _ _⟩
    intro x _
    obtain ⟨e,he,l⟩ := cell_nearD (embedCutsD V) x
    refine ⟨e,he,?_⟩
    rintro y near _ u v ⟨hu,cu⟩ ⟨hv,cv⟩
    have edge := (face_testD _ _ _).mpr ((l y near).replace cu cv)
    exact ⟨fun m => closure u m v hv (Bool.or_eq_true_iff.mpr (.inl edge)),
      fun m => closure v m u hu (Bool.or_eq_true_iff.mpr (.inr edge))⟩
  exact link.mp (start a (by simp))

theorem path_searchD (complete : CompleteD K) (g : OnGrid (embedCutsD V) S)
    (h : RealizesD f S) (a b : VecD Rat d) :
    pathSearchD V f a b = true ↔ ArcD S (embedPointD a) (embedPointD b) := by
  let nodes := safeNodesD V f a b
  let seen := Flood.visit (adjTestD V) nodes.length [a] nodes
  have mem (z : VecD Rat d) : z ∈ nodes → S (embedPointD z) :=
    fun m => (h z).mp (List.mem_filter.mp m).2
  have form : pathSearchD V f a b = true ↔
      (S (embedPointD a) ∧ S (embedPointD b)) ∧ b ∈ seen := by
    change (f a && f b && seen.any (fun z => decide (∀ i, z i = b i))) = true ↔ _
    simp only [Bool.and_eq_true,List.any_eq_true,decide_eq_true_eq,h a,h b]
    constructor
    · rintro ⟨sb,z,hz,e⟩
      exact ⟨sb,by rwa [← show z = b from funext e]⟩
    exact fun c => ⟨c.1,b,c.2,fun _ => rfl⟩
  rw [form]
  have total (x) (sx : S x) : ∃ z ∈ nodes, SameCellD (embedCutsD V) x (embedPointD z) := by
    obtain ⟨z,m,c⟩ := thin_sampleD V x
    exact ⟨z,List.mem_filter.mpr ⟨by simp [m],(h z).mpr (g _ _ c sx)⟩,c⟩
  have pa (ha : S (embedPointD a)) : a ∈ nodes :=
    List.mem_filter.mpr ⟨by simp,(h a).mpr ha⟩
  have pb (hb : S (embedPointD b)) : b ∈ nodes :=
    List.mem_filter.mpr ⟨by simp,(h b).mpr hb⟩
  exact ⟨fun m => (visit_classD complete g nodes mem total (pa m.1.1) (pb m.1.2)).mp m.2,
    fun w => ⟨w.ends,(visit_classD complete g nodes mem total (pa w.ends.1) (pb w.ends.2)).mpr w⟩⟩

end RN
