import RN32Proof.HitBands
open Lean.Grind Std
namespace RN
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
variable {d : Nat} {S : VecD K d → Prop} {p q : VecD K d}
variable {V : CutsD Rat d} {a b : VecD Rat d} {f : VecD Rat d → Bool} {u v : Rat}

def meetsCodeD (closed : Bool) (V : CutsD Rat d) (a b : VecD Rat d) (u : Rat) :=
  (List.finRange d).all fun i => hitAxisD closed (V i) (a i) (b i) u

def coveredByD (closed : Bool) (x : VecD K d) (r : K) (y : VecD K d) :=
  if closed then ClosedBallD x r y else BallD x r y

theorem meets_codeD (closed : Bool) :
    meetsCodeD closed V a b u = true ↔ ∃ y,
      SameCellD (embedCutsD (K:=K) V) y (embedPointD b) ∧
      coveredByD closed (embedPointD a) (ratLineD u) y := by
  cases closed with
  | false =>
    simp only [meetsCodeD,List.all_eq_true,List.mem_finRange,true_implies,
      eval_openD (K:=K),open_hitD,coveredByD,Bool.false_eq_true,ite_false]
    constructor
    · intro h
      exact ⟨fun i => Classical.choose (h i),fun i => (Classical.choose_spec (h i)).1,
        fun i => (Classical.choose_spec (h i)).2⟩
    rintro ⟨y,c,m⟩ i; exact ⟨_,c i,m i⟩
  | true =>
    simp only [meetsCodeD,List.all_eq_true,List.mem_finRange,true_implies,
      eval_closedD (K:=K),closed_hitD,coveredByD,ite_true]
    constructor
    · intro h
      exact ⟨fun i => Classical.choose (h i),fun i => (Classical.choose_spec (h i)).1,
        fun i => (Classical.choose_spec (h i)).2⟩
    rintro ⟨y,c,m⟩ i; exact ⟨_,c i,m i⟩

def unsafeTableD (V : CutsD Rat d) (f : VecD Rat d → Bool) :=
  (thinPointsD V).filter (fun b => !f b)

def tableTestD (closed : Bool) (V : CutsD Rat d) (bad : List (VecD Rat d))
    (a : VecD Rat d) (u : Rat) :=
  bad.all (fun b => !meetsCodeD closed V a b u)

theorem table_correctD (g : OnGrid (embedCutsD V) S) (h : RealizesD f S) (closed : Bool)
    (a : VecD Rat d) (u : Rat) :
    tableTestD closed V (unsafeTableD V f) a u = true ↔
      ∀ x, coveredByD closed (embedPointD a) (ratLineD u) x → S x := by
  simp only [tableTestD,unsafeTableD,List.all_eq_true,List.mem_filter,Bool.not_eq_true']
  constructor
  · intro t x m
    obtain ⟨b,hb,c⟩ := thin_sampleD V x
    have v := (meets_codeD (V:=V) (a:=a) (b:=b) (u:=u) (K:=K) closed).mpr ⟨x,c,m⟩
    have ok : f b = true := by
      by_cases a : f b = false
      · rw [t b ⟨hb,a⟩] at v; contradiction
      grind
    exact g _ _ c.symm ((h b).mp ok)
  intro t b u0
  by_cases m : meetsCodeD closed V a b u = true
  · obtain ⟨x,c,n⟩ := (meets_codeD (K:=K) _).mp m
    have e := (h b).mpr (g _ _ c (t x n))
    rw [u0.2] at e; contradiction
  grind

/-- The optimized table test agrees with the direct fresh-window test at
every center and radius. Both include all lower-dimensional bad cells. -/
theorem table_eqD (g : OnGrid (embedCutsD V) S) (h : RealizesD f S) (closed : Bool)
    (a : VecD Rat d) (u : Rat) :
    tableTestD closed V (unsafeTableD V f) a u = cubeTestD closed V f a u := by
  apply Bool.eq_iff_iff.mpr
  rw [table_correctD g h]
  cases closed
  · exact (open_testD g h a u).symm
  exact (closed_testD g h a u).symm

end RN
