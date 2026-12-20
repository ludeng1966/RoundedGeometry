import RN32Proof.Physical
open Lean.Grind Std
namespace RN
theorem axis_star_memD (a : Axis) (x i : Int) :
    i ∈ a.star x ↔ i = key x ∨
    (a.full.a < key x ∧ wall (key x-1) = x ∧ i = key x-1) ∨
    (key x < a.full.b ∧ wall (key x) = x ∧ i = key x+1) := by
  simp only [Axis.star,Id.run,pure]; split <;> split <;> simp_all <;> grind

theorem star_hullD {a : Axis} {x i : Int} (g : GoodAxisD a)
    (u : a.lo < x ∧ x < a.hi) (h : i ∈ a.star x) :
    meshD (2*i-1) ≤ x ∧ x ≤ meshD (2*i+1) := by
  have t := key_cellD x (by have := g.1;omega) (by have := g.2.1;omega)
  rcases (axis_star_memD a x i).mp h with rfl|⟨_,e,rfl⟩|⟨_,e,rfl⟩
  · exact ⟨t.1,t.2.1⟩
  · rw [mesh_wallD,e]
    have := mesh_strictD (2*(key x-1)-1) (2*(key x-1)+1) (by omega)
    rw [mesh_wallD,e] at this;omega
  · rw [mesh_predD,show key x+1-1 = key x by omega,e]
    have := mesh_strictD (2*(key x+1)-1) (2*(key x+1)+1) (by omega)
    rw [mesh_predD,show key x+1-1 = key x by omega,e] at this;omega

theorem hull_starD {a : Axis} {x i : Int} (g : GoodAxisD a)
    (u : a.lo < x ∧ x < a.hi) (m : a.full.has i)
    (v : meshD (2*i-1) ≤ x ∧ x ≤ meshD (2*i+1)) : i ∈ a.star x := by
  have t := key_cellD x (by have := g.1;omega) (by have := g.2.1;omega)
  have l := t.1; have h := t.2.1
  dsimp only at l h
  apply (axis_star_memD a x i).mpr
  simp only [Seg.has,Bool.and_eq_true,decide_eq_true_eq] at m
  have low := (emb_leD (f:=meshD) mesh_strictD (2*i-1) (2*key x+1)).mp (by omega)
  have high := (emb_leD (f:=meshD) mesh_strictD (2*key x-1) (2*i+1)).mp (by omega)
  by_cases e : i = key x
  · exact .inl e
  rcases (show i = key x-1 ∨ i = key x+1 by omega) with r|r
  · subst i; rw [mesh_predD] at l; rw [mesh_wallD] at v;omega
  · subst i; rw [mesh_wallD] at h;rw [mesh_predD,show key x+1-1 = key x by omega] at v;omega

variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
variable {s : Stmt} {f : Int → K} {a : Axis}

theorem exclude_farD (w : Int → K) (z : K) (l h : Int) :
    ∃ e : K, 0 < e ∧ ∀ y, z-e < y → y < z+e → ∀ i, l ≤ i → i ≤ h → AtRankD w i y →
      w (2*i-1) ≤ z ∧ z ≤ w (2*i+1) := by
  have run (n : Nat) : ∃ e : K, 0 < e ∧ ∀ y, z-e < y → y < z+e → ∀ i, l ≤ i → i < l+n →
      AtRankD w i y → w (2*i-1) ≤ z ∧ z ≤ w (2*i+1) := by
    induction n with
    | zero => exact ⟨1,by grind,by intros;omega⟩
    | succ n ih =>
      obtain ⟨r,hr,old⟩ := ih
      let j := l+(n : Int)
      have one : ∃ e : K, 0 < e ∧ e ≤ r ∧ ∀ y, z-e < y → y < z+e → AtRankD w j y →
          w (2*j-1) ≤ z ∧ z ≤ w (2*j+1) := by
        by_cases a : z < w (2*j-1)
        · by_cases b : r ≤ w (2*j-1)-z
          · exact ⟨r,hr,by grind,by intro y _ h t;have := t.1;grind⟩
          · exact ⟨w (2*j-1)-z,by grind,by grind,by intro y _ h t;have := t.1;grind⟩
        by_cases b : w (2*j+1) < z
        · by_cases c : r ≤ z-w (2*j+1)
          · exact ⟨r,hr,by grind,by intro y h _ t;have := t.2.1;grind⟩
          · exact ⟨z-w (2*j+1),by grind,by grind,by intro y h _ t;have := t.2.1;grind⟩
        exact ⟨r,hr,by grind,by intros;grind⟩
      obtain ⟨e,he,b,g⟩ := one
      refine ⟨e,he,?_⟩
      intro y t u i lo hi h
      by_cases eq : i = j
      · subst i;exact g y t u h
      exact old y (by grind) (by grind) i lo (by unfold j at eq;omega) h
  obtain ⟨e,he,g⟩ := run (h-l+1).toNat
  exact ⟨e,he,fun y a b i m n => g y a b i m (by omega)⟩

def QueryPointD (s : Stmt) (f : Int → K) (p : Array Int) : VecD K (Dim s) :=
  fun i => f p[i.val]!
def StrictQueryD (s : Stmt) (p : Array Int) :=
  ∀ i, i < s.axes.size → s.axes[i]!.lo < p[i]! ∧ p[i]! < s.axes[i]!.hi

theorem star_nearD (hf : EmbedD f) (g : GoodD s) {p} (t : StrictQueryD s p) :
    ∃ e : K, 0 < e ∧ ∀ y, BallD (QueryPointD s f p) e y →
      ClipD s f true y ∧ ∃ r, RankedD f y r ∧ ChoicesD s p r := by
  let x := QueryPointD s f p
  have a : ClipD s f true x := fun i => ⟨hf _ _ (t _ i.isLt).1,hf _ _ (t _ i.isLt).2⟩
  obtain ⟨u,hu,v⟩ := strict_ballD a
  have ex (i : Fin (Dim s)) := exclude_farD (wallAxisD f) (x i)
    s.axes[i.val]!.full.a s.axes[i.val]!.full.b
  let E := fun i => Classical.choose (ex i)
  have spec (i) := Classical.choose_spec (ex i)
  obtain ⟨d,hd,m⟩ := finite_radius E (fun i => (spec i).1)
  have small : ∃ r : K, 0 < r ∧ r ≤ u ∧ r ≤ d := by
    by_cases h : u ≤ d
    · exact ⟨u,by grind⟩
    · exact ⟨d,by grind⟩
  obtain ⟨e,he,eu,ed⟩ := small
  refine ⟨e,he,?_⟩
  intro y h
  have cy := v y (fun i => radius_reduceD (h i) eu)
  obtain ⟨r,b⟩ := clip_rankD hf g cy
  refine ⟨cy,r,b,?_⟩
  intro i
  have full : s.axes[i.val]!.full.has (r i) :=
    rank_insideD (o:=false) hf (g.axes _ i.isLt) (clip_weakD (cy i)) (b i)
  apply hull_starD (g.axes _ i.isLt) (t _ i.isLt) full
  simp only [Seg.has,Bool.and_eq_true,decide_eq_true_eq] at full
  have n := radius_reduceD (radius_reduceD (h i) ed) (m i)
  have z := (spec i).2 (y i) n.1 n.2 (r i) full.1 full.2 (b i)
  exact ⟨(emb_leD hf _ _).mp z.1,(emb_leD hf _ _).mp z.2⟩

theorem star_denseD (hf : EmbedD f) (g : GoodD s) {p} (t : StrictQueryD s p)
    {r} (c : ChoicesD s p r) {e : K} (he : 0 < e) :
    ∃ y, BallD (QueryPointD s f p) e y ∧ ClipD s f true y ∧ RankedD f y r := by
  let x := QueryPointD s f p
  have a : ClipD s f true x := fun i => ⟨hf _ _ (t _ i.isLt).1,hf _ _ (t _ i.isLt).2⟩
  obtain ⟨u,hu,v⟩ := strict_ballD a
  have small : ∃ d : K, 0 < d ∧ d ≤ u ∧ d ≤ e := by
    by_cases h : u ≤ e
    · exact ⟨u,by grind⟩
    · exact ⟨e,by grind⟩
  obtain ⟨d,hd,du,de⟩ := small
  let B : Box (Dim s) := fun i => ⟨r i,r i⟩
  have h : HullD (GridD s f) B x := by
    intro i
    have m := star_hullD (g.axes _ i.isLt) (t _ i.isLt) (c i)
    exact ⟨(emb_leD hf _ _).mpr m.1,(emb_leD hf _ _).mpr m.2⟩
  obtain ⟨y,b,k,_⟩ := perturbD (grid_strictD hf s) (fun _ => Int.le_refl _) h hd
  exact ⟨y,fun i => radius_reduceD (k i) de,v y (fun i => radius_reduceD (k i) du),core_bodyD b⟩

theorem all_cuts_guardD (g : GoodD s) {r} (a : RankInD s true r) :
    AllCutsD s g.dim r ↔ GuardD s g.dim r := by
  unfold AllCutsD GuardD
  apply exists_congr; intro w
  apply and_congr_right; intro m
  apply forall_congr'; intro i
  apply forall_congr'; intro t
  have z := a i
  simp only [Seg.has,Bool.and_eq_true,decide_eq_true_eq] at z ⊢
  exact cut_iff _ _ (span_liveD (rank_nonemptyD a) i.isLt) (g.valid _ m i t).1
    (g.valid _ m i t).2 _ _ z.1 z.2

theorem query_interiorD (hf : EmbedD f) (g : GoodD s) (p : Array Int) :
    admissible s true p ↔ InteriorD (PhysicalD s f) (QueryPointD s f p) := by
  rw [admissible_starD s g.dim]
  constructor
  · rintro ⟨t,h⟩
    obtain ⟨e,he,v⟩ := star_nearD hf g t
    refine ⟨e,he,?_⟩
    intro y a
    obtain ⟨cy,r,b,c⟩ := v y a
    exact (physical_rankD hf g cy b).mpr ((all_cuts_guardD g (rank_clip_inD hf g cy b)).mp (h r c))
  · intro u
    have a := strict_clipD u
    have t : StrictQueryD s p := by
      intro i hi
      have v := a ⟨i,hi⟩
      exact ⟨(emb_ltD hf _ _).mp v.1,(emb_ltD hf _ _).mp v.2⟩
    refine ⟨t,?_⟩
    intro r c
    obtain ⟨e,he,v⟩ := u
    obtain ⟨y,hy,cy,b⟩ := star_denseD hf g t c he
    exact (all_cuts_guardD g (rank_clip_inD hf g cy b)).mpr ((physical_rankD hf g cy b).mp (v y hy))
end RN