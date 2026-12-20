import RN32Proof.DyadicAxis
open Lean.Grind Std
namespace RN
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K]
variable {f : Int → K} {a : Axis}
def InClipD (f : Int → K) (a : Axis) (o : Bool) (x : K) :=
  if o then f a.lo < x ∧ x < f a.hi else f a.lo ≤ x ∧ x ≤ f a.hi
omit [IsLinearOrder K] in
theorem clip_weakD {o : Bool} {x : K} (h : InClipD f a o x) :
    f a.lo ≤ x ∧ x ≤ f a.hi := by
  unfold InClipD at h;split at h
  · exact ⟨(Std.LawfulOrderLT.lt_iff _ _).mp h.1 |>.1,(Std.LawfulOrderLT.lt_iff _ _).mp h.2 |>.1⟩
  · exact h

theorem endsD (hf : EmbedD f) (g : GoodAxisD a) :
    AtRankD (wallAxisD f) a.full.a (f a.lo) ∧ AtRankD (wallAxisD f) a.full.b (f a.hi) := by
  obtain ⟨u,v,t,l,h,_⟩ := g
  rw [l,h]
  exact ⟨key_embedD hf _ u (by omega),key_embedD hf _ (by omega) v⟩

theorem core_spanD (g : GoodAxisD a) (i : Int) :
    a.core.has i ↔ a.lo < a.hi ∧ a.full.has i ∧
      (a.full.a < a.full.b → a.lo = wall a.full.a → i ≠ a.full.a) ∧
      (a.full.a < a.full.b → a.hi = wall (a.full.b-1) → i ≠ a.full.b) := by
  have h := g.2.2.1
  rw [g.2.2.2.2.2]
  simp only [Seg.has,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq]
  split <;> grind

theorem rank_insideD (hf : EmbedD f) (g : GoodAxisD a) {o : Bool} {x : K}
    (u : InClipD f a o x) {i : Int} (h : AtRankD (wallAxisD f) i x) :
    (a.span o).has i := by
  obtain ⟨l,r⟩ := endsD hf g
  have z := clip_weakD u
  have full : a.full.has i := by
    simp only [Seg.has,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨rank_orderD (axis_orderD hf) l h z.1,rank_orderD (axis_orderD hf) h r z.2⟩
  cases o
  · exact full
  change f a.lo < x ∧ x < f a.hi at u
  apply (core_spanD g i).mpr
  refine ⟨(emb_ltD hf _ _).mp (by grind),full,?_,?_⟩
  · intro _ e eq
    have b := h.2.1; simp only [wallAxisD,mesh_wallD,eq,← e] at b;grind
  · intro _ e eq
    have b := h.1; simp only [wallAxisD,mesh_predD,eq,← e] at b;grind

variable [Field K] [OrderedRing K]
theorem span_anchorD (hf : EmbedD f) (g : GoodAxisD a) (o : Bool) (i : Int)
    (m : (a.span o).has i) :
    ∃ x, InClipD f a o x ∧ AtRankD (wallAxisD f) i x ∧
      (o = true → wallAxisD f (2*i-1) < x ∧ x < wallAxisD f (2*i+1)) := by
  obtain ⟨l,h⟩ := endsD hf g
  have w := axis_orderD hf
  have u := (emb_leD hf _ _).mpr g.2.2.1
  have full : a.full.has i := by
    cases o
    · exact m
    · exact ((core_spanD g i).mp m).2.1
  simp only [Seg.has,Bool.and_eq_true,decide_eq_true_eq] at full
  by_cases left : i = a.full.a ∧ o = false
  · obtain ⟨rfl,rfl⟩ := left
    exact ⟨_,⟨by grind,u⟩,l,by simp⟩
  by_cases right : i = a.full.b ∧ o = false
  · obtain ⟨rfl,rfl⟩ := right
    exact ⟨_,⟨u,by grind⟩,h,by simp⟩
  have core (e : o = true) := (core_spanD g i).mp (by subst o;exact m)
  have lh : f a.lo < f a.hi := by
    apply (emb_ltD hf _ _).mpr
    cases o
    · have b := g.2.2.2.1; have c := g.2.2.2.2.1
      have : a.lo ≠ a.hi := by intro eq; rw [eq] at b; grind
      have := g.2.2.1; omega
    · exact (core rfl).1
  let L := wallAxisD f (2*i-1)
  let H := wallAxisD f (2*i+1)
  have lr : L < H := w _ _ (by omega)
  have a1 : f a.lo < H := by
    have t := l.2.1
    by_cases e : i = a.full.a
    · have ne : f a.lo ≠ H := by
        intro eq
        have same : a.lo = wall a.full.a := (emb_eqD hf _ _).mp (by
          simpa only [H,wallAxisD,mesh_wallD,e] using eq)
        have z : o = true := by cases o <;> grind
        by_cases d : a.full.a < a.full.b
        · exact (core z).2.2.1 d same e
        have b := h.2.1
        rw [show a.full.b = i by omega] at b; grind
      unfold H at *; grind
    have v : wallAxisD f (2*a.full.a+1) < H := w _ _ (by omega);grind
  have a2 : L < f a.hi := by
    have t := h.1
    by_cases e : i = a.full.b
    · have ne : f a.hi ≠ L := by
        intro eq
        have same : a.hi = wall (a.full.b-1) := (emb_eqD hf _ _).mp (by
          simpa only [L,wallAxisD,mesh_predD,e] using eq)
        have z : o = true := by cases o <;> grind
        by_cases d : a.full.a < a.full.b
        · exact (core z).2.2.2 d same e
        have b := l.1
        rw [show a.full.a = i by omega] at b; grind
      unfold L at *; grind
    have v : L < wallAxisD f (2*a.full.b-1) := w _ _ (by omega);grind
  have inner : ∃ x, f a.lo < x ∧ x < f a.hi ∧ L < x ∧ x < H := by
    by_cases m : f a.lo ≤ L
    · by_cases n : H ≤ f a.hi
      · exact ⟨(L+H)/2,by grind⟩
      · exact ⟨(L+f a.hi)/2,by grind⟩
    · by_cases n : H ≤ f a.hi
      · exact ⟨(f a.lo+H)/2,by grind⟩
      · exact ⟨(f a.lo+f a.hi)/2,by grind⟩
  obtain ⟨x,lo,hi,b,c⟩ := inner
  refine ⟨x,by unfold InClipD;split <;> grind,?_,fun _ => ⟨b,c⟩⟩
  unfold AtRankD InAxis; unfold L H at *; grind
end RN