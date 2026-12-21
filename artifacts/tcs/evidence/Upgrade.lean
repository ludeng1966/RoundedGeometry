import RoundedGeometry

/-!
R4.9 extensions to RoundedGeometry 2.4.0. All geometric predicates
below refer to the shared library's actual rows and eroded sets.
-/
open Lean.Grind Std RN Wiring Margin Unified
namespace Upgrade
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]


namespace Chains
open Wiring.Rows

/-- Count with one model-count query at any supported precision.
The other direction uses the dummy-variable query. -/
theorem metric_pair (complete : CompleteD K) (A : CNF) (σ : Bool) (p : Nat)
    (l : A.r+10 ≤ p) (h : 128*(6*A.m) ≤ 2^p) :
    (∀ n, Answer K (A.serial 2 (by decide) p l h) σ n ↔
      n = CNF.num 2 (2^A.r) A.offset A.K) ∧
    (∀ n, Answer K A.query σ n → A.recover n = A.K) := by
  refine ⟨fun n => ?_, fun _ a => A.single_query complete a⟩
  rw [answer_iff complete, CNF.counts]

/-- A nonnegative integer function represented by a difference of two
counting functions. No truncated subtraction is used. -/
def Difference {X : Type} (sharp : (X → Nat) → Prop) (c : X → Nat) :=
  ∃ u v, sharp u ∧ sharp v ∧ ∀ x, u x = v x + c x

/-- Closure-level equivalence. The reduction into CNF, the class of
counters and its addition rule remain explicit parameters. -/
theorem gap_iff (complete : CompleteD K) {X : Type} (σ : Bool)
    (sharp : (X → Nat) → Prop)
    (plus : ∀ u v, sharp u → sharp v → sharp (fun x => u x + v x))
    (A : X → CNF) (p : X → Nat)
    (l : ∀ x, (A x).r+10 ≤ p x) (h : ∀ x, 128*(6*(A x).m) ≤ 2^(p x))
    (sat : sharp (fun x => (A x).K))
    (off : sharp (fun x => 2 + (A x).offset))
    (size : sharp (fun x => 2^(A x).r))
    (c : X → Nat)
    (correct : ∀ x, Answer K ((A x).serial 2 (by decide) (p x) (l x) (h x)) σ (c x)) :
    Difference sharp c ↔ SmallGap sharp (fun x => 0 < (A x).K) := by
  have eq (x : X) : c x + 2^(A x).r + (decide (0 < (A x).K)).toNat =
      2 + (A x).offset + (A x).K := by
    rw [(answer_iff complete _ _ _).mp (correct x)]
    exact CNF.identity (by rfl)
  have sum := plus _ _ off sat
  constructor
  · rintro ⟨u,v,hu,hv,H⟩
    refine ⟨_,_,plus _ _ sum hv,plus _ _ size hu,?_⟩
    intro x
    have e := eq x
    have t := H x
    by_cases a : 0 < (A x).K <;> simp [a] at e ⊢ <;> omega
  rintro ⟨u,v,hu,hv,H⟩
  refine ⟨_,_,plus _ _ sum hv,plus _ _ size hu,?_⟩
  intro x
  have e := eq x
  by_cases a : 0 < (A x).K
  · have := (H x).1 a
    simp [a] at e
    omega
  have := (H x).2 a
  simp [a] at e
  omega
end Chains

namespace Spectra
open Wiring.Frame Unified.Rails
open Unified.Rails.Endpoint (SupOne)
variable {d : Nat} {S : VecD K d → Prop} {W : CutsD K d} {p q : VecD K d}

def feasible (S : VecD K d → Prop) (p q : VecD K d) (r : K) :=
  0 ≤ r ∧ ArcD (SafeMargin S r) p q

/-- On a bounded finite grid, one open cube test implements the lower limit. -/
theorem lower_test (complete : CompleteD K) (grid : OnGrid W S) (box : BoxBoundD S) :
    SameComponentD (SafeOpenD S 1) p q ↔ LowerPathsD S p q 1 :=
  (limit_triangleD complete grid box (show (0:K) < 1 by grind)).1.symm

theorem beyond_test (complete : CompleteD K) (grid : OnGrid W S) :
    ArcD (SafeMargin (InteriorD S) 1) p q ↔ ∃ r, 1 < r ∧ feasible S p q r := by
  have ne : (0:K) ≤ 1 := by grind
  rw [(grid.strict_grid ne).arc_iff_poly complete]
  change ErodedPathD (InteriorD S) p q 1 ↔ _
  rw [← strict_margin_iff_interior complete ne,strictMargin]
  apply exists_congr
  intro r
  apply and_congr_right
  intro h
  have m : 0 ≤ r := by grind
  rw [feasible,and_iff_right m,(grid.closed_grid m).arc_iff_poly complete]
  rfl

/-- No promise on the supremum, the probes or nonemptiness. -/
theorem half_open (complete : CompleteD K) (grid : OnGrid W S) (box : BoxBoundD S) :
    (∀ r, feasible S p q r ↔ 0 ≤ r ∧ r < 1) ↔
      SameComponentD (SafeOpenD S 1) p q ∧ ¬ ArcD (SafeMargin S 1) p q := by
  rw [lower_test complete grid box]
  constructor
  · intro h
    refine ⟨fun r a b => ((h r).mpr ⟨a,b⟩).2,fun g => ?_⟩
    have := ((h 1).mp ⟨by grind,g⟩).2
    grind
  rintro ⟨lo,no⟩ r
  refine ⟨fun h => ⟨h.1,?_⟩,fun h => ⟨h.1,lo _ h.1 h.2⟩⟩
  by_cases a : r < 1
  · exact a
  exact False.elim (no (h.2.down (by grind)))

theorem sup_one (complete : CompleteD K) (grid : OnGrid W S) (box : BoxBoundD S) :
    SupOne (feasible S p q) ↔
      SameComponentD (SafeOpenD S 1) p q ∧ ¬ ArcD (SafeMargin (InteriorD S) 1) p q := by
  rw [lower_test complete grid box,beyond_test complete grid]
  constructor
  · rintro ⟨ub,lub⟩
    constructor
    · intro r _ lt
      by_cases a : ∀ s, feasible S p q s → s ≤ r
      · have := lub r a
        grind
      simp only [Classical.not_forall] at a
      obtain ⟨s,h,g⟩ := a
      exact h.2.down (by grind)
    rintro ⟨s,h,g⟩
    have := ub s g
    grind
  rintro ⟨lo,no⟩
  constructor
  · intro r h
    by_cases a : r ≤ 1
    · exact a
    exact False.elim (no ⟨r,by grind,h⟩)
  intro u b
  have : 0 ≤ u := b 0 ⟨by grind,lo _ (by grind) (by grind)⟩
  by_cases h : u < 1
  · have := b ((u+1)/2) ⟨by grind,lo _ (by grind) (by grind)⟩
    grind
  grind

/-- The bypass realizes the half-open language exactly on false inputs. -/
theorem bypass_false (complete : CompleteD K) (f : Formula) :
    (∀ r : K, Endpoint.radii f r ↔ 0 ≤ r ∧ r < 1) ↔ ¬ Truth f := by
  constructor
  · intro h t
    have := ((h 1).mp ((Endpoint.endpoint complete f).mpr t)).2
    grind
  intro h r
  rw [Endpoint.exact_spectrum complete]
  simp [h]

/-- The unfilled construction realizes the supremum language on true inputs. -/
theorem unfilled_true (complete : CompleteD K) (f : Formula) :
    let t := prec f + 1
    SupOne (feasible (CrossPaper.body K f t) (ShiftedProbe f K t (start f))
      (ShiftedProbe f K t (stop f))) ↔ Truth f := by
  dsimp only
  have one : step K f (prec f+1) = 1 := by
    simpa [Semiring.pow_zero] using (scale_clear (K:=K) f 0)
  constructor
  · intro h
    by_cases y : Truth f
    · exact y
    have z := h.2 0 (fun r g => False.elim (y ((exact_closed complete g.1).mp g.2).1))
    grind
  intro y
  constructor
  · intro r g
    have u := ((exact_closed complete g.1).mp g.2).2
    rwa [one] at u
  intro u h
  exact h 1 ⟨by grind,(exact_closed complete (by grind)).mpr ⟨y,by rw [one]; grind⟩⟩

end Spectra


namespace Decode
open Wiring.Rows
variable {f : Spec} {c i : Nat}
def covers (I : Interval) (x : Int) := I.lo ≤ x ∧ x ≤ I.hi

theorem cut_point (I : Interval) (x y : Int) :
    (∃ J ∈ cut y I, covers J x) ↔ covers I x ∧ x ≠ y := by
  unfold Wiring.Rows.cut
  split
  · simp [covers]; omega
  split <;> split <;> simp [covers] <;> omega

theorem split_point (I : Interval) (L : List Int) (x : Int) :
    (∃ J ∈ splitAtMarks I L, covers J x) ↔ covers I x ∧ x ∉ L := by
  induction L generalizing I with
  | nil => simp [splitAtMarks]
  | cons y ys ih =>
    rw [splitAtMarks]
    constructor
    · rintro ⟨J,w,h⟩
      obtain ⟨T,t,a⟩ := List.mem_flatMap.mp w
      obtain ⟨b,u⟩ := (ih T).mp ⟨J,a,h⟩
      obtain ⟨d,e⟩ := (cut_point I x y).mp ⟨T,t,b⟩
      exact ⟨d,by simp [e,u]⟩
    rintro ⟨a,n⟩
    simp only [List.mem_cons,_root_.not_or] at n
    obtain ⟨T,t,b⟩ := (cut_point I x y).mpr ⟨a,n.1⟩
    obtain ⟨J,w,h⟩ := (ih T).mpr ⟨b,n.2⟩
    exact ⟨J,List.mem_flatMap.mpr ⟨T,t,w⟩,h⟩

theorem mark_in (f : Spec) (t : Mark) (a : t.bit < f.r) :
    (wide f).lo < mark f t ∧ mark f t < (wide f).hi := by
  have u : 4 ≤ exp t := by unfold exp; omega
  have v : exp t ≤ peak f := by unfold exp peak; omega
  have l := block_mono f (show exp t-1 < peak f by omega)
  have r := block_mono f (show 2 < exp t-1 by omega)
  have := tick_size f
  have := mark_bounds f u v t.prime
  simp only [wide,farL,xmax,mark]
  omega

theorem mark_unique (f : Spec) (t u : Mark) (a : t.bit < f.r) (b : u.bit < f.r)
    (e : mark f t = mark f u) : t = u := by
  have x : 4 ≤ exp t := by unfold exp; omega
  have y : 4 ≤ exp u := by unfold exp; omega
  have := tick_size f
  have A := mark_bounds f x (show exp t ≤ peak f by unfold exp peak; omega) t.prime
  have B := mark_bounds f y (show exp u ≤ peak f by unfold exp peak; omega) u.prime
  unfold mark at e
  have d : exp t = exp u := by
    by_cases g : exp t < exp u
    · have := block_mono f (show exp t-1 < exp u-1 by omega)
      omega
    by_cases h : exp u < exp t
    · have := block_mono f (show exp u-1 < exp t-1 by omega)
      omega
    omega
  rw [d] at e
  have p : t.prime = u.prime := by
    unfold markM at e
    cases g : t.prime <;> cases h : u.prime <;> simp [g,h] at e ⊢ <;> omega
  cases t; cases u
  simp only [exp] at d p ⊢
  congr 1 <;> omega

theorem z_distinct (f : Spec) (x y : Int) (h : oneZ f x = oneZ f y) : x = y := by
  have a := congrArg Interval.lo h
  simp only [oneZ,zOut,zM] at a
  omega

theorem band_nontrivial (f : Spec) (t : Bool) : (zBand f t).lo < (zBand f t).hi := by
  have := top_size f
  cases t <;> simp [zBand,lowZ,highZ,zOut,zM,Wiring.Rows.block] <;> omega

theorem only_lane (a : c < f.m) (b : i < f.d) (I : Interval) :
    Word.mk I (oneZ f (lane f c i)) ∈ words f ↔
    I ∈ splitAtMarks (wide f) ((f.cuts c i).map (mark f)) := by
  rw [in_words]
  refine ⟨?_,fun h => .inl ⟨c,i,I,a,b,h,rfl⟩⟩
  rintro (⟨v,j,U,m,n,t,e⟩|⟨v,r,_,odd,e⟩|⟨s,_,e⟩)
  · have z := z_distinct f _ _ (congrArg Word.vert e : oneZ f (lane f c i) = oneZ f (lane f v j))
    have h := lane_bounds a b
    have k := lane_bounds m n
    have cv : c = v := by
      by_cases w : c < v
      · have := base_step f w; omega
      by_cases w : v < c
      · have := base_step f w; omega
      omega
    subst v
    have ij : i = j := by unfold lane at z; omega
    have iu : I = U := congrArg Word.horiz e
    rwa [ij,iu]
  · have z := z_distinct f _ _ (congrArg Word.vert e : oneZ f (lane f c i) = oneZ f r)
    have := lane_bounds a b
    omega
  · have z : oneZ f (lane f c i) = zBand f s := congrArg Word.vert e
    have h := band_nontrivial f s
    rw [← z] at h
    simp [oneZ] at h

/-- Input here is the unordered rectangle list and the public row frame. -/
def missing (ws : List Word) (z : Interval) (x : Int) : Bool :=
  !(ws.any fun w => decide (w.vert = z ∧ w.horiz.lo ≤ x ∧ x ≤ w.horiz.hi))

theorem decoded (ws : List Word) (perm : ws.Perm (words f))
    (a : c < f.m) (b : i < f.d) (t : Mark) (ht : t.bit < f.r) :
    missing ws (oneZ f (lane f c i)) (mark f t) = true ↔ t ∈ f.cuts c i := by
  have eq : (∃ w ∈ ws, w.vert = oneZ f (lane f c i) ∧ covers w.horiz (mark f t)) ↔
      (∃ I ∈ splitAtMarks (wide f) ((f.cuts c i).map (mark f)), covers I (mark f t)) := by
    constructor
    · rintro ⟨⟨I,z⟩,w,g,h⟩
      change z = _ at g
      subst z
      exact ⟨I,(only_lane a b I).mp (perm.mem_iff.mp w),h⟩
    rintro ⟨I,w,h⟩
    exact ⟨_,perm.mem_iff.mpr ((only_lane a b I).mpr w),rfl,h⟩
  have mm : mark f t ∈ (f.cuts c i).map (mark f) ↔ t ∈ f.cuts c i := by
    rw [List.mem_map]
    constructor
    · rintro ⟨u,h,w⟩
      have := mark_unique f u t (f.scope c a i b u h) ht w
      rwa [← this]
    exact fun h => ⟨t,h,rfl⟩
  have r := mark_in f t ht
  have y : covers (wide f) (mark f t) := by unfold covers; omega
  rw [split_point,mm,and_iff_right y] at eq
  simp only [missing,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,List.any_eq_true,decide_eq_true_eq]
  unfold covers at eq
  rw [eq]
  simp

end Decode


namespace Decode
open Wiring.Rows
variable {f : Spec}

theorem band_distinct (f : Spec) (a b : Bool) (h : zBand f a = zBand f b) : a = b := by
  have := top_size f
  have u := congrArg Interval.lo h
  cases a <;> cases b <;> simp [zBand,zOut,zM,lowZ,Wiring.Rows.block] at u ⊢ <;> omega

def hasBand (ws : List Word) (z : Interval) := ws.any fun w => decide (w.vert = z)

theorem band_read (ws : List Word) (perm : ws.Perm (words f)) (t : Bool) :
    hasBand ws (zBand f t) = true ↔ enabled f t := by
  simp only [hasBand,List.any_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨w,m,h⟩
    have a := band_nontrivial f t
    rw [← h] at a
    rcases in_words.mp (perm.mem_iff.mp m) with
      ⟨_,_,_,_,_,_,rfl⟩|⟨_,_,_,_,rfl⟩|⟨u,b,rfl⟩
    · simp [oneZ] at a
    · simp [oneZ] at a
    have g := band_distinct f u t h
    rwa [← g]
  intro b
  exact ⟨_,perm.mem_iff.mpr (in_words.mpr (.inr (.inr ⟨t,b,rfl⟩))),rfl⟩

theorem pillar_count (ws : List Word) (perm : ws.Perm (words f)) :
    (hasBand ws (zBand f false)).toNat + (hasBand ws (zBand f true)).toNat = f.b := by
  have x := band_read ws perm false
  have y := band_read ws perm true
  have := f.terms
  cases h : hasBand ws (zBand f false) <;> cases g : hasBand ws (zBand f true) <;>
    simp [enabled,g,h] at x y ⊢ <;> omega

theorem singleton_index {w : Word} (h : w ∈ words f) (e : w.vert.lo = w.vert.hi) :
    ∃ r, 0 ≤ r ∧ r ≤ J f ∧ w.vert = oneZ f r := by
  rcases in_words.mp h with ⟨c,i,_,a,b,_,rfl⟩|⟨v,r,u,_,rfl⟩|⟨t,_,rfl⟩
  · exact ⟨_,(lane_bounds a b).1,(lane_bounds a b).2.1,rfl⟩
  · exact ⟨r,(rod_iff.mp u).2.1,(rod_iff.mp u).2.2.1,rfl⟩
  have := band_nontrivial f t
  change (zBand f t).lo = (zBand f t).hi at e
  omega

/-- The last lane survives even when consecutive landmark ranks were deleted. -/
theorem last_lane (ws : List Word) (perm : ws.Perm (words f)) :
    hasBand ws (oneZ f (J f)) = true ∧
    ∀ w ∈ ws, w.vert.lo = w.vert.hi → w.vert.lo ≤ zOut f (J f) := by
  constructor
  · let c := f.m - 1
    let i := f.d - 1
    have a : c < f.m := by have := f.blocks; unfold c; omega
    have b : i < f.d := by have := f.lanes; unfold i; omega
    have e : lane f c i = J f := by
      have g := base_succ f c
      rw [show c+1=f.m by unfold c; omega,base_last] at g
      unfold Wiring.Rows.stride at g
      unfold lane i
      omega
    have r := (mark_in f ⟨0,false⟩ (by have := f.vars; exact this))
    have l : covers (wide f) (wide f).lo := by unfold covers; omega
    have n : (wide f).lo ∉ (f.cuts c i).map (mark f) := by
      intro h
      obtain ⟨t,y,g⟩ := List.mem_map.mp h
      have := (mark_in f t (f.scope _ a _ b _ y)).1
      omega
    obtain ⟨I,u,_⟩ := (split_point _ _ _).mpr ⟨l,n⟩
    rw [← e]
    simp only [hasBand,List.any_eq_true,decide_eq_true_eq]
    exact ⟨_,perm.mem_iff.mpr ((only_lane a b I).mpr u),rfl⟩
  intro w h e
  obtain ⟨r,_,u,g⟩ := singleton_index (perm.mem_iff.mp h) e
  rw [g]
  simp only [oneZ,zOut,zM]
  omega


/-- The largest singleton row determines the number of blocks or rows. -/
theorem dimensions (ws : List Word) (perm : ws.Perm (words f)) (j : Int)
    (top : hasBand ws (oneZ f j) = true)
    (maximal : ∀ w ∈ ws, w.vert.lo = w.vert.hi → w.vert.lo ≤ zOut f j) :
    j = J f ∧ (f.m = 1 → j+2 = 2*(f.d:Int)) ∧
    (f.d = 3 → j+2 = 6*(f.m:Int)) := by
  obtain ⟨last,bound⟩ := last_lane ws perm
  simp only [hasBand,List.any_eq_true,decide_eq_true_eq] at top last
  obtain ⟨w,h,g⟩ := top
  obtain ⟨v,a,b⟩ := last
  have l := bound w h (by rw [g]; rfl)
  have r := maximal v a (by rw [b]; rfl)
  rw [g] at l
  rw [b] at r
  simp only [oneZ,zOut,zM] at l r
  have eq : j = J f := by omega
  refine ⟨eq,?_,?_⟩
  · intro y
    simp [eq,J,y]
  · intro y
    simp [eq,J,y] <;> omega

theorem literal_read (A : CNF) (b p : Nat) (e : b ≤ 2) (l : A.r+10 ≤ p)
    (h : 128*(6*A.m) ≤ 2^p) (ws : List Word)
    (perm : ws.Perm (words (A.serial b e p l h))) (a : c < A.m) (u : i < 3)
    (t : Mark) (ht : t.bit < A.r) :
    let g := A.serial b e p l h
    missing ws (oneZ g (lane g c i)) (mark g t) = true ↔ t = A.lit c i := by
  exact (decoded ws perm a u t ht).trans List.mem_singleton

end Decode

namespace Parallel
open Wiring.Rows

/- At the maximum possible size each variable pair and position clique
supplies exactly one vertex. Cross edges alone constrain these choices. -/
def edge (A : CNF) (c j i : Nat) (b : Bool) : Prop :=
  ((A.lit c j).bit = i ∧ b ≠ (A.lit c j).prime) ∨
  ∃ a, a < j ∧ (A.lit c a).bit = i ∧ b = (A.lit c a).prime

theorem no_edge (A : CNF) (v : Bits) (c : Fin A.m) (j : Fin 3) :
    (∀ i, i < A.r → ¬edge A c j i (v i)) ↔
      CNF.holds v (A.lit c j) = true ∧
      ∀ a, a < j.val → CNF.holds v (A.lit c a) ≠ true := by
  simp only [CNF.holds, ne_eq, beq_iff_eq]
  constructor
  · intro h
    constructor
    · exact Classical.byContradiction fun ne =>
        h _ (A.bound c c.isLt j j.isLt) (.inl ⟨rfl,ne⟩)
    · intro a ha e
      exact h _ (A.bound c c.isLt a (Nat.lt_trans ha j.isLt)) (.inr ⟨a,ha,rfl,e⟩)
  · rintro ⟨h,t⟩ i _ (⟨rfl,u⟩ | ⟨a,ha,rfl,u⟩)
    · exact u h
    · exact t a ha u

def first (A : CNF) (v : Bits) (c : Fin A.m) : Fin 3 :=
  if CNF.holds v (A.lit c 0) then 0 else
  if CNF.holds v (A.lit c 1) then 1 else 2

theorem unique_position (A : CNF) (v : Bits) (c : Fin A.m) (j : Fin 3) :
    (∀ i, i < A.r → ¬edge A c j i (v i)) ↔
      A.clause c v = true ∧ j = first A v c := by
  rw [no_edge]
  have test : A.clause c v = (CNF.holds v (A.lit c 0) ||
      CNF.holds v (A.lit c 1) || CNF.holds v (A.lit c 2)) := by
    simp [CNF.clause, show List.range 3 = [0,1,2] by decide, Bool.or_assoc]
  rw [test]
  unfold first
  have all : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases all with rfl|rfl|rfl <;> simp <;> grind

def independentChoice (A : CNF) (v : Bits) (pick : Fin A.m → Fin 3) : Prop :=
  ∀ c : Fin A.m, ∀ i, i < A.r → ¬edge A c (pick c) i (v i)

theorem complete_choice (A : CNF) (v : Bits) (pick : Fin A.m → Fin 3) :
    independentChoice A v pick ↔ A.sat v = true ∧ pick = first A v := by
  simp only [independentChoice, unique_position, CNF.sat, List.all_eq_true, List.mem_range]
  constructor
  · intro h
    exact ⟨fun c hc => (h ⟨c,hc⟩).1,funext fun c => (h c).2⟩
  · rintro ⟨h,rfl⟩ c
    exact ⟨h c c.isLt,rfl⟩

open scoped Classical in
/-- Number of available vertices in a clause clique once variable values
are fixed. All three positions are tried, even for repeated literals. -/
noncomputable def positions (A : CNF) (v : Bits) (c : Nat) :=
  if c < A.m then
    ([(0:Fin 3),1,2].filter (fun j : Fin 3 => decide
      (∀ i, i < A.r → ¬edge A c j i (v i)))).length
  else 0

theorem positions_count (A : CNF) (v : Bits) (c : Nat) (hc : c < A.m) :
    positions A v c = (A.clause c v).toNat := by
  classical
  have e (j : Fin 3) : (∀ i, i < A.r → ¬edge A c j i (v i)) ↔
      A.clause c v = true ∧ j = first A v ⟨c,hc⟩ := unique_position A v ⟨c,hc⟩ j
  have cases : first A v ⟨c,hc⟩ = 0 ∨ first A v ⟨c,hc⟩ = 1 ∨ first A v ⟨c,hc⟩ = 2 := by omega
  rcases cases with t|t|t <;> cases u : A.clause c v <;>
    simp [positions,hc,e,t,u] <;> decide

noncomputable def top (A : CNF) :=
  weight A.r fun v => ((List.range A.m).map (positions A v)).prod

theorem top_count (A : CNF) : top A = A.K := by
  unfold top CNF.K count
  apply congrArg (weight A.r)
  funext v
  suffices ∀ L : List Nat, (∀ i ∈ L, i < A.m) →
      (L.map (positions A v)).prod = (L.all (fun c => A.clause c v)).toNat from
    this (List.range A.m) (fun _ h => List.mem_range.mp h)
  intro L
  induction L with
  | nil => simp
  | cons c L ih =>
    intro ok
    rw [List.map_cons,List.prod_cons,List.all_cons,positions_count A v c (ok c (by simp)),
      ih (fun i hi => ok i (by simp [hi]))]
    cases (A.clause c v) <;> simp

/-- A subset of the clone graph is independent exactly when its
support is independent, equivalently the complement covers the edges. -/
def support {V : Type} {m : Nat} (pick : V → Fin m → Prop) (x : V) :=
  ∃ i, pick x i

theorem clone_cover {V : Type} {m : Nat} (E : V → V → Prop) (pick : V → Fin m → Prop) :
    (∀ x y, E x y → ∀ i j, pick x i → ¬pick y j) ↔
      ∀ x y, E x y → ¬support pick x ∨ ¬support pick y := by
  constructor
  · intro h x y e
    by_cases s : support pick x
    · obtain ⟨i,hi⟩ := s
      exact .inr fun ⟨j,hj⟩ => h x y e i j hi hj
    · exact .inl s
  · intro h x y e i j a b
    exact (h x y e).elim (fun t => t ⟨i,a⟩) (fun t => t ⟨j,b⟩)

/-- On a block of m clones every mask except the empty mask is available. -/
theorem nonempty_masks (m : Nat) :
    count m (fun v => !matchesAll (fun _ b => !b) v m) = 2^m-1 := by
  let empty := fun v => matchesAll (fun _ b => !b) v m
  have E : count m empty = 1 := by
    unfold empty
    rw [choices_count]
    induction m <;> simp_all [choices]
  have all : weight m (fun _ => 1) = 2^m := by
    clear E empty
    induction m with
    | zero => rfl
    | succ n ih => rw [weight_step, Nat.pow_succ]; simp [ih, Nat.mul_two]
  have add := weight_add m (fun v => (!empty v).toNat) (fun v => (empty v).toNat)
  have one : (fun v => (!empty v).toNat + (empty v).toNat) = (fun _ => 1) := by
    funext v
    cases empty v <;> rfl
  rw [one,all] at add
  change count m (fun v => !empty v) = _
  unfold count at E ⊢
  rw [E] at add
  exact (Nat.sub_eq_of_eq_add add).symm

def evaluation (base : Nat) (coeff : Nat → Nat) (n : Nat) :=
  total n (fun j => coeff j * base^j)

theorem lower_digits {base : Nat} (coeff : Nat → Nat) (n : Nat)
    (bound : ∀ j, j < n → coeff j < base) :
    evaluation base coeff n < base^n := by
  induction n with
  | zero => simp [evaluation]
  | succ k ih =>
    have lo := ih (fun j a => bound j (by omega))
    have hi := Nat.mul_le_mul_right (base^k) (show coeff k+1 ≤ base from bound k (by omega))
    unfold evaluation at *
    rw [total_succ,Nat.pow_succ,Nat.mul_comm (base^k)]
    rw [Nat.succ_mul] at hi
    omega

theorem digit_query {F : Type} [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F]
    [Lean.Grind.Field F] [Lean.Grind.OrderedRing F] (complete : RN.CompleteD F)
    (H : Mono) (σ : Bool) (coeff : Nat → Nat) (v k n : Nat) (hv : 1 ≤ v)
    (bound : ∀ j, j ≤ k → coeff j ≤ 2^v)
    (expansion : H.K = evaluation (2^(v+1)-1) coeff (k+1))
    (ans : Answer F H.rows σ n) :
    ((n-H.offset) / (2^(v+1)-1)^k) % (2^(v+1)-1) = coeff k := by
  have h : 2 ≤ 2^v := Nat.pow_le_pow_right (n:=2) (i:=1) (by decide) hv
  have big : 2^v < 2^(v+1)-1 := by rw [Nat.pow_succ]; omega
  have lo := lower_digits (base:=2^(v+1)-1) coeff k
    (fun j a => Nat.lt_of_le_of_lt (bound j (by omega)) big)
  rw [(monotone_query complete H σ).2 n ans,expansion]
  unfold evaluation at *
  rw [total_succ,Nat.add_mul_div_right (H:=by omega),Nat.div_eq_of_lt lo,Nat.zero_add,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (bound k (by omega)) big)]

/-- For a graph with the stated independence coefficients and blow-up
identity, one parallel-row answer recovers the original CNF count. -/
theorem graph_recovery {F : Type} [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F]
    [Lean.Grind.Field F] [Lean.Grind.OrderedRing F] (complete : RN.CompleteD F)
    (A : CNF) (H : Mono) (σ : Bool) (coeff : Nat → Nat) (v n : Nat) (hv : 1 ≤ v)
    (bound : ∀ j, j ≤ A.r+A.m → coeff j ≤ 2^v)
    (high : coeff (A.r+A.m) = top A)
    (expansion : H.K = evaluation (2^(v+1)-1) coeff (A.r+A.m+1))
    (ans : Answer F H.rows σ n) :
    ((n-H.offset) / (2^(v+1)-1)^(A.r+A.m)) % (2^(v+1)-1) = A.K := by
  rw [digit_query complete H σ coeff v (A.r+A.m) n hv bound expansion ans,high,top_count]

end Parallel
end Upgrade

