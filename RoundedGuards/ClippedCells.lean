import RealAxis
open Lean.Grind Std RN Margin
namespace Wiring.RealAxis
attribute [local instance] Semiring.natCast Ring.intCast
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
variable {δ x y e : K} {F : Rank.Format} {i j k l u : Int}

theorem slot_hull (h : Slot δ F l u i x) : lower δ F l i ≤ x ∧ x ≤ upper δ F u i := by
  unfold Slot InClip Cell at h
  unfold lower upper; split <;> split <;> grind

theorem left_clip (d : 0 < δ) (F : Rank.Format) (h : l ≤ i) :
    centre δ F l ≤ lower δ F l i ∧ wall δ F (i-1) ≤ lower δ F l i := by
  unfold lower
  have := around d F l
  split
  · rename_i eq; subst i; grind
  have := monotone d F (i:=l) (j:=i-1) (by omega)
  grind

theorem right_clip (d : 0 < δ) (F : Rank.Format) (h : i ≤ u) :
    upper δ F u i ≤ centre δ F u ∧ upper δ F u i ≤ wall δ F i := by
  unfold upper
  have := around d F u
  split
  · rename_i eq; subst i; grind
  have := monotone d F (i:=i) (j:=u-1) (by omega)
  grind

theorem slot_inside (d : 0 < δ) (a : l ≤ i) (b : i ≤ u)
    (m : lower δ F l i < x) (n : x < upper δ F u i) : Slot δ F l u i x := by
  have := left_clip d F a; have := right_clip d F b
  exact ⟨⟨by grind,by grind⟩,.inl (by grind),.inl (by grind)⟩

theorem clipped_width (d : 0 < δ) (F : Rank.Format) (v : l < u) (i : Int) :
    lower δ F l i+δ ≤ upper δ F u i := by
  have := around d F i
  unfold lower upper
  split <;> split <;> first | omega | grind

theorem clipped_center (d : 0 < δ) (F : Rank.Format) (a : l < i) (b : i < u) :
    lower δ F l i+δ ≤ centre δ F i ∧ centre δ F i+δ ≤ upper δ F u i := by
  rw [lower,upper,ite_eq_right (by omega),ite_eq_right (by omega)]
  exact around d F i

theorem meeting (d : 0 < δ) (a : l ≤ i) (b : i ≤ u) (c : l ≤ j) (m : j ≤ u)
    (s : lower δ F l i ≤ x ∧ x ≤ upper δ F u i)
    (t : lower δ F l j ≤ x ∧ x ≤ upper δ F u j) : Next i j := by
  have := right_clip d F b; have := right_clip d F m
  have := left_clip d F a; have := left_clip d F c
  by_cases h : i+1 < j
  · have := skips d F (i:=i) (j:=j-1) (by omega); grind
  by_cases h' : j+1 < i
  · have := skips d F (i:=j) (j:=i-1) (by omega); grind
  unfold Next; omega

theorem neighbor (d : 0 < δ) (F : Rank.Format) (a : l ≤ i) (b : j ≤ u) (h : j=i+1) :
    upper δ F u i = lower δ F l j ∧
    (Slot δ F l u i (upper δ F u i) ∨ Slot δ F l u j (upper δ F u i)) := by
  have x : i≠u := by omega
  have y : j≠l := by omega
  have p := left_clip d F (show l ≤ j by omega)
  have t := right_clip d F (show i ≤ u by omega)
  rw [lower,ite_eq_right y,show j-1=i by omega] at p
  rw [upper,ite_eq_right x] at t
  rw [upper,ite_eq_right x,lower,ite_eq_right y,show j-1=i by omega]
  refine ⟨rfl,?_⟩
  have inB : InClip δ F l u (wall δ F i) := ⟨p.1,t.1⟩
  by_cases e : i%2=0
  · exact .inl ⟨inB,.inl (skips d F (by omega)),.inr ⟨rfl,(Rank.parity F i).mpr e⟩⟩
  exact .inr ⟨inB,.inr ⟨by rw [show j-1=i by omega],(Rank.parity F j).mpr (by omega)⟩,
    .inl (skips d F (by omega))⟩

/-- The half-step embedding translates exact sums back to the wall
test on integer encodings. No operand is rounded twice in this lemma. -/
theorem real_sum (d : 0 < δ) (F : Rank.Format) (i j k : Int) :
    Cell δ F k (centre δ F i + centre δ F j) ↔
      Rank.cell F 1 k (2*(Rank.val F i + Rank.val F j)) := by
  rw [centre,centre,← embed_add,← Int.mul_add]
  simp only [Cell,wall,Rank.cell,Rank.span,(embed_order d _ _).1,(embed_order d _ _).2]

end Wiring.RealAxis
