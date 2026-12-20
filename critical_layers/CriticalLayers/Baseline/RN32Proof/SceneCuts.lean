import RN32Proof.RationalMargin
import RN32Proof.ComputeCandidates

open Lean.Grind Std
namespace RN
set_option exponentiation.threshold 2048
set_option maxRecDepth 8192
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
variable {d : Nat} {S : VecD K d → Prop} {p q : VecD K d}
variable {s : Stmt} {D : DenQ} {g : Scene s}

section
attribute [local instance] Semiring.natCast Ring.intCast
theorem rat_valD (D : DenQ) (a : Int) :
    ratLineD (K:=K) (Rat.divInt a ((2:Int)^1074 * multQ D)) = valQ D a := by
  have p : 0 < (2:Int)^1074 := Int.pow_pos (by decide)
  have q : 0 < multQ D := by unfold multQ; have := D.property; omega
  have m := OrderedRing.pos_intCast_of_pos (R:=K) _ p
  have n := OrderedRing.pos_intCast_of_pos (R:=K) _ q
  have h := ratFractionD (K:=K) a ((2:Int)^1074 * multQ D)
    (Int.mul_ne_zero (by omega) (by omega))
  rw [Ring.intCast_mul,Ring.intCast_pow,Ring.intCast_ofNat] at h
  rw [Ring.intCast_pow,Ring.intCast_ofNat] at m
  unfold valQ dyadicD
  grind

theorem RatValueD.scene (D : DenQ) (a : Int) : RatValueD (valQ (K:=K) D a) :=
  ⟨_,rat_valD D a⟩

end

def sceneBandD (D : DenQ) (l h : Int) :=
  wallQ D (-top-1) < l ∧ l ≤ h ∧ h < wallQ D top

def SceneFiniteD (D : DenQ) (g : Scene s) := ∀ i, sceneBandD D (g.l i) (g.h i)

theorem wall_embD : EmbedD (fun k => dyadicD (K:=K) (wall k)) := by
  intro i j ll
  have h := axis_orderD (dyadic_orderD (K:=K)) (2*i+1) (2*j+1) (by omega)
  unfold wallAxisD at h
  rwa [mesh_wallD,mesh_wallD] at h

theorem wallQ_incD (D : DenQ) {i j : Int} (lt : i < j) : wallQ D i < wallQ D j := by
  have h := wall_embD (K:=Rat) i j lt
  dsimp only at h
  rw [← vw D,← vw D] at h
  by_cases le : wallQ D j ≤ wallQ D i
  · have := (emb_leD (val_order D (K:=Rat)) _ _).mpr le
    grind
  omega

/-- Lower bounds locate precisely the walls inside the clipped interval,
including equalities. No enumeration of all finite IEEE ranks is needed. -/
def indicesD (D : DenQ) (l h : Int) : List Int :=
  let a := lower (fun k => decide (l ≤ wallQ D k)) (-top) top
  let b := lower (fun k => decide (h < wallQ D k)) (-top) top
  (List.range (b-a).toNat).map fun j : Nat => a+(j:Int)

theorem indices_memD {l h i : Int} (b : sceneBandD D l h) :
    i ∈ indicesD D l h ↔ l ≤ wallQ D i ∧ wallQ D i ≤ h := by
  have mono : ∀ i j : Int, i ≤ j → wallQ D i ≤ wallQ D j := by
    intro x y le
    by_cases eq : x = y
    · rw [eq]; omega
    have := wallQ_incD D (i:=x) (j:=y) (by omega)
    omega
  obtain ⟨l0,l1,l2⟩ := lower_spec (fun k => decide (l ≤ wallQ D k))
    (by simp only [decide_eq_true_eq]; intro x y xy t; have := mono x y xy; omega)
    (-top) top (by decide)
  obtain ⟨h0,h1,h2⟩ := lower_spec (fun k => decide (h < wallQ D k))
    (by simp only [decide_eq_true_eq]; intro x y xy t; have := mono x y xy; omega)
    (-top) top (by decide)
  simp only [indicesD,List.mem_map,List.mem_range]
  constructor
  · rintro ⟨j,jl,eq⟩
    have m := l2 i (by omega) (by omega)
    have n := h2 i (by omega) (by omega)
    simp only [decide_eq_true_eq] at m n
    omega
  rintro ⟨le,he⟩
  obtain ⟨left,_,right⟩ := b
  have a : -top ≤ i := by
    by_cases w : i ≤ -top-1
    · have := mono _ _ w; omega
    omega
  have u : i < top := by
    by_cases w : top ≤ i
    · have := mono _ _ w; omega
    omega
  have m := l2 i a u
  have n := h2 i a u
  simp only [decide_eq_true_eq] at m n
  refine ⟨(i-lower (fun k => decide (l ≤ wallQ D k)) (-top) top).toNat,by omega,by omega⟩

def tickRatD (D : DenQ) (a : Int) := Rat.divInt a ((2:Int)^1074*multQ D)
def pinsRatD (D : DenQ) (a : TickVector s) : VecD Rat (Dim s) := fun i => tickRatD D (a i)

def clippedCutsD (D : DenQ) (l h : Int) : List Rat :=
  tickRatD D l :: tickRatD D h :: (indicesD D l h).map (fun k => dyadicD (wall k))

def sceneCutsD (D : DenQ) (g : Scene s) : CutsD Rat (Dim s) :=
  fun i => clippedCutsD D (g.l i) (g.h i)

theorem embed_pinD (a : TickVector s) :
    embedPointD (K:=K) (pinsRatD D a) = lift D a := funext fun _ => rat_valD D _

theorem clip_cutsD (D : DenQ) (l h : Int) :
    (clippedCutsD D l h).map (ratLineD (K:=K)) =
    valQ D l :: valQ D h :: (indicesD D l h).map (fun k => dyadicD (wall k)) := by
  simp only [clippedCutsD,tickRatD,List.map_cons,List.map_map,Function.comp_def,
    rat_valD,← rationalLineD.units]

theorem clip_rank_sameD {l h : Int} {x y : K} (b : sceneBandD D l h)
    (band : SameBand ((clippedCutsD D l h).map ratLineD) x y)
    (xl : valQ D l ≤ x) (xu : x ≤ valQ D h) :
    (valQ D l ≤ y ∧ y ≤ valQ D h) ∧
    ∀ k, AtRankD (wallAxisD dyadicD) k x → AtRankD (wallAxisD dyadicD) k y := by
  rw [clip_cutsD] at band
  have yl := (band _ (List.mem_cons_self ..)).2.mp xl
  have yu := (band _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))).1.mp xu
  have cmp (i : Int) : (x ≤ dyadicD (wall i) ↔ y ≤ dyadicD (wall i)) ∧
      (dyadicD (wall i) ≤ x ↔ dyadicD (wall i) ≤ y) := by
    by_cases below : wallQ D i < l
    · have := val_order (K:=K) D _ _ below
      rw [vw] at this
      grind
    by_cases above : h < wallQ D i
    · have := val_order (K:=K) D _ _ above
      rw [vw] at this
      grind
    exact band _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_map.mpr ⟨i,(indices_memD b).mpr (by omega),rfl⟩)))
  refine ⟨⟨yl,yu⟩,?_⟩
  intro k atX
  have := cmp (k-1)
  have := cmp k
  simp only [AtRankD,InAxis,wallAxisD,mesh_predD,mesh_wallD] at atX ⊢
  grind

theorem scene_onGridD (ok : SceneFiniteD D g) :
    OnGrid (embedCutsD (sceneCutsD D g)) (RegionQ (K:=K) D g) := by
  rintro x y cell ⟨b,hd,u,rank,guard⟩
  have t := fun i => clip_rank_sameD (ok i) (cell i) (b i).1 (b i).2
  exact ⟨fun i => (t i).1,hd,u,fun i => (t i).2 _ (rank i),guard⟩

omit [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] in
theorem scene_boundedD (D : DenQ) (g : Scene s) : BoxBoundD (RegionQ (K:=K) D g) :=
  ⟨lift D g.l,lift D g.h,fun _ h => h.1⟩

end RN
