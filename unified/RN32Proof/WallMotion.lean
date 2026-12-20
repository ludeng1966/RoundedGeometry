import RN32Proof.PLMap
import RN32Proof.ShiftBands

open Lean.Grind Std
namespace RN
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
variable {d : Nat} {S : VecD K d → Prop} {p q : VecD K d}
variable {W : CutsD K d} {w : List K} {x y z : K}
variable {s t u v : K}

def wallTagsD (w : List K) := w.map (fun a => (a,false)) ++ w.map (fun a => (a,true))
def sweepD (s : K) (a : K × Bool) := if a.2 then a.1+s else a.1-s

def AlignedD (W : CutsD K d) (s t : K) :=
  ∀ i, PL.Agree (wallTagsD (W i)) (sweepD s) (sweepD t)

def ClearIntervalD (W : CutsD K d) (s t : K) :=
  ∀ i, ∀ a ∈ W i, ∀ b ∈ W i, a < b → (b-a)/2 < s ∨ t < (b-a)/2

theorem ClearIntervalD.align (h : ClearIntervalD W s t) (hs : 0 < s)
    (su : s ≤ u) (ut : u ≤ t) (sv : s ≤ v) (vt : v ≤ t) : AlignedD W u v := by
  intro i a ha b hb
  simp only [wallTagsD,List.mem_append,List.mem_map] at ha hb
  rcases ha with ⟨a,ha,rfl⟩|⟨a,ha,rfl⟩ <;> rcases hb with ⟨b,hb,rfl⟩|⟨b,hb,rfl⟩
    <;> have ab := h i a ha b hb
    <;> have ba := h i b hb a ha
    <;> simp only [sweepD,Bool.false_eq_true,ite_false,ite_true] <;> grind

omit [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] in
theorem AlignedD.symm (h : AlignedD W s t) : AlignedD W t s := fun i => (h i).symm

noncomputable def motionD (W : CutsD K d) (s t : K) (p : VecD K d) : VecD K d :=
  fun i => PL.move (wallTagsD (W i)) (sweepD s) (sweepD t) (p i)

theorem motion_idD (W : CutsD K d) (t : K) (p : VecD K d) : motionD W t t p = p :=
  funext fun _ => PL.move_id _ _ _

theorem AlignedD.back (a : AlignedD W s t) (p : VecD K d) :
    motionD W t s (motionD W s t p) = p := funext fun i => (a i).back (p i)

theorem AlignedD.comp (a : AlignedD W s t) (b : AlignedD W t u) (p : VecD K d) :
    motionD W t u (motionD W s t p) = motionD W s u p :=
  funext fun i => (a i).comp (b i) _

theorem AlignedD.control (a : AlignedD W s t) (p : VecD K d) {δ : K}
    (lo : s-δ ≤ t) (hi : t ≤ s+δ) : ClosedBallD p δ (motionD W s t p) := by
  intro i
  apply (a i).control (p i) (by grind)
  intro l _
  unfold sweepD
  split <;> grind

def ContinuousD (F : VecD K d → VecD K d) :=
  ∀ p r, 0 < r → ∃ e : K, 0 < e ∧ ∀ q, BallD p e q → BallD (F p) r (F q)

theorem AlignedD.continuous (a : AlignedD W s t) : ContinuousD (motionD W s t) := by
  intro p r hr
  let h := fun i => (a i).cont (p i) r hr
  let k := fun i => Classical.choose (h i)
  have z := fun i => Classical.choose_spec (h i)
  obtain ⟨e,he,low⟩ := finite_radius k (fun i => (z i).1)
  refine ⟨e,he,?_⟩
  intro q near i
  have := low i
  have := near i
  unfold k at *
  exact (z i).2 _ (by grind) (by grind)

/-- Joint continuity in the source radius and point, relative to the
order stratum. First move back to the reference source radius. -/
theorem AlignedD.joint (a : AlignedD W s t) (p : VecD K d) (r : K) (hr : 0 < r) :
    ∃ e : K, 0 < e ∧ ∀ u, AlignedD W u s → s-e < u → u < s+e →
      ∀ q, BallD p e q → BallD (motionD W s t p) r (motionD W u t q) := by
  obtain ⟨b,hb,near⟩ := a.continuous p r hr
  refine ⟨b/2,by grind,?_⟩
  intro u h lo hi q hq
  rw [← h.comp a]
  apply near
  intro i
  have := h.control q (δ:=b/2) (by grind) (by grind) i
  have := hq i
  grind

theorem AlignedD.cuts (a : AlignedD W s t) (p : VecD K d) (i : Fin d)
    {c : K} (hc : c ∈ W i) :
    (p i+s ≤ c ↔ motionD W s t p i+t ≤ c) ∧
    (c ≤ p i+s ↔ c ≤ motionD W s t p i+t) ∧
    (p i-s ≤ c ↔ motionD W s t p i-t ≤ c) ∧
    (c ≤ p i-s ↔ c ≤ motionD W s t p i-t) := by
  let m := PL.move (wallTagsD (W i)) (sweepD s) (sweepD t)
  have l : m (c-s) = c-t :=
    (a i).cut (c,false) (List.mem_append.mpr (.inl (List.mem_map.mpr ⟨c,hc,rfl⟩)))
  have u : m (c+s) = c+t :=
    (a i).cut (c,true) (List.mem_append.mpr (.inr (List.mem_map.mpr ⟨c,hc,rfl⟩)))
  have A := (a i).le (p i) (c-s)
  have B := (a i).le (c-s) (p i)
  have C := (a i).le (p i) (c+s)
  have D := (a i).le (c+s) (p i)
  unfold m at l u
  unfold motionD
  rw [l] at A B
  rw [u] at C D
  grind

theorem AlignedD.closed (a : AlignedD W s t) (g : OnGrid W S) (hs : 0 ≤ s)
    (h : SafeMargin S s p) : SafeMargin S t (motionD W s t p) := by
  intro y hy
  have ex (i) : ∃ v, p i-s ≤ v ∧ v ≤ p i+s ∧ SameBand (W i) (y i) v := by
    have yp := hy i
    by_cases low : y i < p i-s
    · refine ⟨p i-s,by grind,by grind,?_⟩
      intro c hc
      have := a.cuts p i hc
      grind
    by_cases high : p i+s < y i
    · refine ⟨p i+s,by grind,by grind,?_⟩
      intro c hc
      have := a.cuts p i hc
      grind
    exact ⟨y i,by grind,by grind,fun _ _ => ⟨Iff.rfl,Iff.rfl⟩⟩
  let v := fun i => Classical.choose (ex i)
  have b := fun i => Classical.choose_spec (ex i)
  have c : SameCellD W y v := fun i => (b i).2.2
  exact g v y c.symm (h v (fun i => ⟨(b i).1,(b i).2.1⟩))

theorem AlignedD.opened (a : AlignedD W s t) (g : OnGrid W S) (hs : 0 < s)
    (h : SafeOpenD S s p) : SafeOpenD S t (motionD W s t p) := by
  refine g.pass_open hs ?_ h
  intro i c hc
  have k := a.cuts p i hc
  exact ⟨k.1.mp,k.2.2.2.mp⟩

def HomeomorphismD (F G : VecD K d → VecD K d) :=
  ContinuousD F ∧ ContinuousD G ∧ (∀ p, G (F p) = p) ∧ (∀ p, F (G p) = p)

theorem grid_homeomorphismD (g : OnGrid W S) (a : AlignedD W s t) (hs : 0 < s) (ht : 0 < t) :
    HomeomorphismD (motionD W s t) (motionD W t s) ∧
    ∀ z, (SafeMargin S s z ↔ SafeMargin S t (motionD W s t z)) ∧
      (SafeMargin (InteriorD S) s z ↔ SafeMargin (InteriorD S) t (motionD W s t z)) ∧
      (SafeOpenD S s z ↔ SafeOpenD S t (motionD W s t z)) := by
  refine ⟨⟨a.continuous,a.symm.continuous,a.back,a.symm.back⟩,fun z =>
    ⟨⟨a.closed g (by grind),?_⟩,⟨a.closed g.interior (by grind),?_⟩,⟨a.opened g hs,?_⟩⟩⟩
  · intro k
    have := a.symm.closed g (by grind) k
    rwa [a.back] at this
  · intro k
    have := a.symm.closed g.interior (by grind) k
    rwa [a.back] at this
  · intro k
    have := a.symm.opened g ht k
    rwa [a.back] at this

omit [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] in
theorem ArcD.image {T : VecD K d → Prop} {F : VecD K d → VecD K d}
    (h : ArcD S p q) (c : ContinuousD F) (sub : ∀ x, S x → T (F x)) :
    ArcD T (F p) (F q) := by
  obtain ⟨f,rfl,rfl,k,v⟩ := h
  refine ⟨fun t => F (f t),rfl,rfl,fun t l u => sub _ (k t l u),?_⟩
  intro t l u r hr
  obtain ⟨e,he,near⟩ := c (f t) r hr
  obtain ⟨η,hη,d⟩ := v t l u e he
  exact ⟨η,hη,fun j a b m n => near _ (d j a b m n)⟩

end RN
