import RN32Proof.Paths
open Lean.Grind Std
namespace RN
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K]
variable {d : Nat}
def HullD (w : Fin d → Int → K) (b : Box d) (p : VecD K d) :=
  ∀ i, w i (2*(b i).a-1) ≤ p i ∧ p i ≤ w i (2*(b i).b+1)
def CoreD (w : Fin d → Int → K) (b : Box d) (p : VecD K d) :=
  ∀ i, w i (2*(b i).a-1) < p i ∧ p i < w i (2*(b i).b+1)
theorem core_bodyD {w : Fin d → Int → K} {b : Box d} {p : VecD K d}
    (h : CoreD w b p) : RealBox w b p := by
  intro i; have := h i; unfold InAxis; grind

theorem core_openD {w : Fin d → Int → K} {b : Box d} {p : VecD K d}
    (h : CoreD w b p) : InteriorD (CoreD w b) p := by
  obtain ⟨r,a,u⟩ := finite_radius (fun i => p i-w i (2*(b i).a-1))
    (by intro i; have := h i; grind)
  obtain ⟨s,c,v⟩ := finite_radius (fun i => w i (2*(b i).b+1)-p i)
    (by intro i; have := h i; grind)
  by_cases t : r ≤ s
  · exact ⟨r,a,fun y g i => by have := u i; have := v i; have := g i; grind⟩
  · exact ⟨s,c,fun y g i => by have := u i; have := v i; have := g i; grind⟩

omit [Field K] [LE K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] in
theorem center_coreD {w : Fin d → Int → K} (hw : IncreasingD w) {b : Box d} (hb : liveND b) :
    CoreD w b (centerD w b) := fun i =>
  ⟨hw i _ _ (by omega),hw i _ _ (by have := hb i; unfold Seg.live at this; omega)⟩

theorem hull_pathD {w : Fin d → Int → K} (hw : IncreasingD w) {b : Box d} (hb : liveND b)
    {U : VecD K d → Prop} (inc : ∀ p, CoreD w b p → U p) {p : VecD K d}
    (hp : U p) (h : HullD w b p) : PolyD U p (centerD w b) := by
  apply PolyD.leg
  intro t ht hu
  by_cases e : t = 0
  · rw [e,show affineD p (centerD w b) 0 = p by funext i; unfold affineD; grind]; exact hp
  exact inc _ (fun i => strict_legD (h i) (center_coreD hw hb i) (by grind) hu)

theorem common_faceD {w : Fin d → Int → K} (hw : IncreasingD w) {x y : Box d}
    {p a b : VecD K d} (xp : HullD w x p) (yp : HullD w y p)
    (xa : HullD w x a) (yb : HullD w y b)
    (same : ∀ i j, a i ≠ b i → a j ≠ b j → i = j)
    (off : ∀ i, a i ≠ p i) : touch true x y := by
  have axis (i) : near (x i) (y i) ∧ (¬ overlap (x i) (y i) → a i ≠ b i) := by
    have u := xp i; have v := yp i; have g := xa i; have h := yb i
    have f := off i
    have l : (x i).a ≤ (y i).b+1 := by
      by_cases t : (x i).a ≤ (y i).b+1
      · exact t
      have := hw i (2*(y i).b+1) (2*(x i).a-1) (by omega); grind
    have r : (y i).a ≤ (x i).b+1 := by
      by_cases t : (y i).a ≤ (x i).b+1
      · exact t
      have := hw i (2*(x i).b+1) (2*(y i).a-1) (by omega); grind
    simp only [near,overlap,Bool.and_eq_true,decide_eq_true_eq]
    refine ⟨⟨l,r⟩,?_⟩
    intro t e
    have : 2*(x i).a-1 = 2*(y i).b+1 ∨ 2*(y i).a-1 = 2*(x i).b+1 := by omega
    rcases this with z|z
    · rw [z] at u g; grind
    · rw [z] at v h; grind
  rw [touch_spec]
  exact ⟨fun i => (axis i).1,fun i j a b => same i j ((axis i).2 a) ((axis j).2 b)⟩

theorem perturb_axisD {a b p r : K} (ab : a < b) (ap : a ≤ p) (pb : p ≤ b) (hr : 0 < r) :
    ∃ y, a < y ∧ y < b ∧ p-r < y ∧ y < p+r ∧ y ≠ p := by
  by_cases h : p < b
  · by_cases u : b < p+r
    · exact ⟨(p+b)/2,by grind⟩
    · exact ⟨(p+(p+r))/2,by grind⟩
  · by_cases u : p-r < a
    · exact ⟨(p+a)/2,by grind⟩
    · exact ⟨(p+(p-r))/2,by grind⟩

theorem perturbD {w : Fin d → Int → K} (hw : IncreasingD w) {b : Box d} (hb : liveND b)
    {p : VecD K d} (h : HullD w b p) {r : K} (hr : 0 < r) :
    ∃ y, CoreD w b y ∧ BallD p r y ∧ ∀ i, y i ≠ p i := by
  have g (i) := perturb_axisD (hw i (2*(b i).a-1) (2*(b i).b+1)
    (by have := hb i; unfold Seg.live at this; omega)) (h i).1 (h i).2 hr
  let y := fun i => Classical.choose (g i)
  have a (i) := Classical.choose_spec (g i)
  exact ⟨y,fun i => ⟨(a i).1,(a i).2.1⟩,fun i => ⟨(a i).2.2.1,(a i).2.2.2.1⟩,
    fun i => (a i).2.2.2.2⟩

def TileGraphD (A : Nat → Prop) (b : Nat → Box d) (o : Bool) : Graph :=
  fun i j => A i ∧ A j ∧ touch o (b i) (b j)
def UnionD (A : Nat → Prop) (w : Fin d → Int → K) (b : Nat → Box d) (p : VecD K d) :=
  ∃ i, A i ∧ RealBox w (b i) p
theorem local_hullsD {w : Fin d → Int → K} (hw : IncreasingD w)
    {A : Nat → Prop} {b : Nat → Box d} (live : ∀ i, A i → liveND (b i))
    (finite : ∃ n, ∀ i, A i → i < n) (p : VecD K d) :
    ∃ r : K, 0 < r ∧ ∀ y, BallD p r y → ∀ i, A i → RealBox w (b i) y → HullD w (b i) p := by
  obtain ⟨n,hn⟩ := finite
  obtain ⟨U,⟨r,hr,h⟩,g⟩ := (metricD K d).avoid (fun i => RealBox w (b i)) p n
  exact ⟨r,hr,fun y t i a z => (closureD hw (live i a) p).mp (g y (h y t) i (hn i a) z)⟩

theorem face_starD {w : Fin d → Int → K} (hw : IncreasingD w)
    {A : Nat → Prop} {b : Nat → Box d} (live : ∀ i, A i → liveND (b i))
    (finite : ∃ n, ∀ i, A i → i < n) {p : VecD K d} (hp : InteriorD (UnionD A w b) p)
    {i j} (ai : A i) (aj : A j) (hi : HullD w (b i) p) (hj : HullD w (b j) p) :
    Walk (TileGraphD A b true) i j := by
  obtain ⟨s,hs,u⟩ := local_hullsD hw live finite p
  obtain ⟨t,ht,v⟩ := hp
  have small : ∃ r : K, 0 < r ∧ r ≤ s ∧ r ≤ t := by
    by_cases h : s ≤ t
    · exact ⟨s,by grind⟩
    · exact ⟨t,by grind⟩
  obtain ⟨r,hr,rs,rt⟩ := small
  obtain ⟨x,cx,bx,ox⟩ := perturbD hw (live i ai) hi hr
  obtain ⟨y,cy,by',oy⟩ := perturbD hw (live j aj) hj hr
  let z := fun (n : Nat) (k : Fin d) => if k.val < n then y k else x k
  have ball (n) : BallD p r (z n) := by
    intro k; unfold z; split
    · exact by' k
    · exact bx k
  have off (n k) : z n k ≠ p k := by unfold z; split; exact oy k; exact ox k
  have cover (n) := v (z n) (fun k => by have := ball n k; grind)
  have hull (n a) (ha : A a) (h : RealBox w (b a) (z n)) :=
    u (z n) (fun k => by have := ball n k; grind) a ha h
  have step (n : Nat) : ∀ a, A a → RealBox w (b a) (z n) → Walk (TileGraphD A b true) i a := by
    induction n with
    | zero =>
      intro a ha h
      apply Walk.edge
      refine ⟨ai,ha,common_faceD hw hi (hull 0 a ha h) (a:=z 0) (b:=z 0) ?_ ?_ (by grind) (off 0)⟩
      · exact fun k => by simpa [z] using (show _ ∧ _ from
          And.intro (core_bodyD cx k).1 (core_bodyD cx k).2.1)
      · exact fun k => ⟨(h k).1,(h k).2.1⟩
    | succ n ih =>
      intro a ha h
      obtain ⟨c,hc,g⟩ := cover n
      apply (ih c hc g).trans
      apply Walk.edge
      refine ⟨hc,ha,common_faceD hw (hull n c hc g) (hull (n+1) a ha h)
        (a:=z n) (b:=z (n+1)) (fun k => ⟨(g k).1,(g k).2.1⟩)
        (fun k => ⟨(h k).1,(h k).2.1⟩) ?_ (off n)⟩
      intro k m e f
      unfold z at e f; split at e <;> split at e <;> split at f <;> split at f <;> grind
  exact step d j aj (by simpa [z] using core_bodyD cy)
end RN