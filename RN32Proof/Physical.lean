import RN32Proof.SupportD
open Lean.Grind Std
namespace RN
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K]
variable {s : Stmt} {f : Int → K} {o : Bool}
def GridD (s : Stmt) (f : Int → K) : Fin (Dim s) → Int → K := fun _ => wallAxisD f
def ClipD (s : Stmt) (f : Int → K) (o : Bool) (x : VecD K (Dim s)) :=
  ∀ i : Fin (Dim s), InClipD f s.axes[i.val]! o (x i)
def RankedD (f : Int → K) {d : Nat} (x : VecD K d) (u : Point d) :=
  ∀ i, AtRankD (wallAxisD f) (u i) (x i)
def PhysicalD (s : Stmt) (f : Int → K) (x : VecD K (Dim s)) :=
  ClipD s f false x ∧ ∃ hd : 0 < s.axes.size, ∃ u, RankedD f x u ∧ GuardD s hd u
omit [LE K] [IsLinearOrder K] [LawfulOrderLT K] in
theorem grid_strictD (hf : EmbedD f) (s : Stmt) : IncreasingD (GridD s f) :=
  fun _ => axis_orderD hf

theorem clip_rectD (s : Stmt) (f : Int → K) (o : Bool) : RectD (ClipD s f o) := by
  intro x y a b z h i
  have u := a i; have v := b i; have t := h i
  unfold InClipD at *; split <;> grind

theorem clip_rankD (hf : EmbedD f) (g : GoodD s) {x : VecD K (Dim s)} (u : ClipD s f o x) :
    ∃ r, RankedD f x r := by
  have a (i : Fin (Dim s)) :=
    rank_existsD (axis_orderD hf) (endsD hf (g.axes _ i.isLt)).1 (endsD hf (g.axes _ i.isLt)).2
      (clip_weakD (u i)).1 (clip_weakD (u i)).2
  exact ⟨_,fun i => Classical.choose_spec (a i)⟩
theorem rank_clip_inD (hf : EmbedD f) (g : GoodD s) {x : VecD K (Dim s)} {r}
    (u : ClipD s f o x) (v : RankedD f x r) : RankInD s o r :=
  fun i => rank_insideD hf (g.axes _ i.isLt) (u i) (v i)

theorem rank_realD (hf : EmbedD f) {x : VecD K (Dim s)} {r} (v : RankedD f x r)
    (i : Nat) : RealBox (GridD s f) (block s o i) x ↔ ∀ d, (block s o i d).has (r d) :=
  forall_congr' (fun d => rank_boxD (axis_orderD hf) (v d) _)

theorem physical_rankD (hf : EmbedD f) (g : GoodD s) {x : VecD K (Dim s)} {r}
    (u : ClipD s f o x) (v : RankedD f x r) : PhysicalD s f x ↔ GuardD s g.dim r := by
  constructor
  · rintro ⟨_,hd,t,a,b⟩
    have eq : t = r := by
      funext i
      exact Int.le_antisymm (rank_orderD (axis_orderD hf) (a i) (v i) (by grind))
        (rank_orderD (axis_orderD hf) (v i) (a i) (by grind))
    subst t;exact b
  · exact fun h => ⟨fun i => clip_weakD (u i),g.dim,r,v,h⟩

theorem physical_unionD (hf : EmbedD f) (g : GoodD s) {x : VecD K (Dim s)}
    (u : ClipD s f o x) :
    PhysicalD s f x ↔ UnionD (ActiveD s o) (GridD s f) (block s o) x := by
  obtain ⟨r,h⟩ := clip_rankD hf g u
  rw [physical_rankD hf g u h,guard_unionD g.dim g.valid (rank_clip_inD hf g u h)]
  exact exists_congr fun i => and_congr_right fun _ => (rank_realD hf h i).symm

variable [Field K] [OrderedRing K]
def TrackD (s : Stmt) (f : Int → K) (o : Bool) :=
  if o then InteriorD (PhysicalD s f) else PhysicalD s f

theorem clip_anchorsD (hf : EmbedD f) (g : GoodD s) (o : Bool) :
    ∃ c : Nat → VecD K (Dim s), ∀ i, ActiveD s o i →
      ClipD s f o (c i) ∧ AnchorD (GridD s f) (block s o i) o (c i) := by
  classical
  have one (i) (a : ActiveD s o i) :
      ∃ p, ClipD s f o p ∧ AnchorD (GridD s f) (block s o i) o p := by
    have mem (d : Fin (Dim s)) : (s.axes[d.val]!.span o).has (block s o i d).a := by
      have u := active_spanD g.dim a d
      have h := a.2.2 d
      simp only [Seg.has,Bool.and_eq_true,decide_eq_true_eq,Seg.live] at *; omega
    have get (d : Fin (Dim s)) := span_anchorD hf (g.axes _ d.isLt) o _ (mem d)
    let p := fun d => Classical.choose (get d)
    have t (d) := Classical.choose_spec (get d)
    refine ⟨p,fun d => (t d).1,?_⟩
    unfold AnchorD; split
    · rename_i e
      intro d
      have v := (t d).2.2 e
      have high := (emb_leD (axis_orderD hf) (2*(block s o i d).a+1) (2*(block s o i d).b+1)).mpr
        (by have := a.2.2 d; unfold Seg.live at this;omega)
      exact ⟨v.1,by unfold GridD p;grind⟩
    · intro d
      apply (rank_boxD (axis_orderD hf) (t d).2.1 _).mpr
      simp only [Seg.has,Bool.and_eq_true,decide_eq_true_eq]
      exact ⟨Int.le_refl _,a.2.2 d⟩
  let c := fun i => if h : ActiveD s o i then Classical.choose (one i h) else fun _ => 0
  exact ⟨c,fun i h => by simp only [c,dite_eq_left h]; exact Classical.choose_spec (one i h)⟩

theorem strict_clipD {x : VecD K (Dim s)} (h : InteriorD (PhysicalD s f) x) : ClipD s f true x := by
  obtain ⟨r,hr,u⟩ := h
  intro i
  have l := (u (fun k => x k-r/2) (fun k => by dsimp;grind)).1 i
  have t := (u (fun k => x k+r/2) (fun k => by dsimp;grind)).1 i
  simp only [InClipD,ite_true,Bool.false_eq_true,ite_false] at l t ⊢;grind

theorem strict_ballD {x : VecD K (Dim s)} (u : ClipD s f true x) : InteriorD (ClipD s f true) x := by
  have h (i : Fin (Dim s)) : f s.axes[i.val]!.lo < x i ∧ x i < f s.axes[i.val]!.hi := u i
  obtain ⟨r,a,v⟩ := finite_radius (fun i : Fin (Dim s) => x i-f s.axes[i.val]!.lo)
    (by intro i; have := h i;grind)
  obtain ⟨t,b,w⟩ := finite_radius (fun i : Fin (Dim s) => f s.axes[i.val]!.hi-x i)
    (by intro i; have := h i;grind)
  unfold InteriorD ClipD
  simp only [InClipD,ite_true]
  by_cases e : r ≤ t
  · exact ⟨r,a,fun z g i => by have := v i;have := w i;have := g i;grind⟩
  · exact ⟨t,b,fun z g i => by have := v i;have := w i;have := g i;grind⟩

theorem track_eqD (hf : EmbedD f) (g : GoodD s) (o : Bool) :
    TrackD s f o = CutDomainD (ClipD s f o) (ActiveD s o) (GridD s f) (block s o) o := by
  funext x; apply propext
  cases o
  · change PhysicalD s f x ↔ ClipD s f false x ∧ UnionD _ _ _ x
    exact ⟨fun h => ⟨h.1,(physical_unionD hf g h.1).mp h⟩,fun ⟨c,h⟩ => (physical_unionD hf g c).mpr h⟩
  · change InteriorD (PhysicalD s f) x ↔ ClipD s f true x ∧ InteriorD (UnionD (ActiveD s true)
      (GridD s f) (block s true)) x
    constructor
    · intro h
      have c := strict_clipD h
      obtain ⟨r,t,u⟩ := (metricD K (Dim s)).inter x _ _ (strict_ballD c) h
      exact ⟨c,r,t,fun z v => (physical_unionD hf g (u z v).1).mp (u z v).2⟩
    · rintro ⟨c,h⟩
      obtain ⟨r,t,u⟩ := (metricD K (Dim s)).inter x _ _ (strict_ballD c) h
      exact ⟨r,t,fun z v => (physical_unionD hf g (u z v).1).mpr (u z v).2⟩

theorem physical_countD (complete : CompleteD K) (hf : EmbedD f) (g : GoodD s)
    {n : Nat} (h : Count (Plain (fullGraph s o)) n) : ComponentsD (TrackD s f o) n := by
  rw [track_eqD hf g]
  rw [active_plainD s o g.dim] at h
  obtain ⟨c,a⟩ := clip_anchorsD hf g o
  exact clipped_countD complete (grid_strictD hf s) (fun _ u => u.2.2) (active_finiteD s o)
    (clip_rectD s f o) a h
end RN