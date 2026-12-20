import RN32Proof.SceneCuts

open Lean.Grind Std
namespace RN
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
variable {s : Stmt} {D : DenQ} {g : Scene s}

/-- Compare a rational input with the k-th IEEE wall, assigning an exact
tie to the even rank. The two outside boundaries are checked separately. -/
def takesLeftD (x : Rat) (k : Int) : Bool :=
  decide (x < dyadicD (wall k) ∨ (x = dyadicD (wall k) ∧ k%2 = 0))

def inputRankD (x : Rat) := lower (takesLeftD x) (-top) top

theorem takes_leftD (x : Rat) (i : Int) :
    takesLeftD x i = true ↔
    ratLineD (K:=K) x < dyadicD (wall i) ∨
      (ratLineD (K:=K) x = dyadicD (wall i) ∧ i%2 = 0) := by
  have same (v : Rat) : ratLineD (K:=K) x = ratLineD v ↔ x = v := by
    have := rat_ltD (K:=K) x v
    have := rat_ltD (K:=K) v x
    grind
  unfold takesLeftD
  rw [decide_eq_true_eq,(rationalLineD (K:=K)).units,rat_ltD,same]

theorem input_rankD (x : Rat)
    (lo : dyadicD (wall (-top-1)) < ratLineD (K:=K) x)
    (hi : ratLineD (K:=K) x < dyadicD (wall top)) :
    AtRankD (wallAxisD dyadicD) (inputRankD x) (ratLineD (K:=K) x) := by
  have inc : ∀ i j, i ≤ j → takesLeftD x i → takesLeftD x j := by
    intro i j le v
    by_cases eq : i = j
    · exact eq ▸ v
    have h := wall_embD (K:=Rat) i j (by omega)
    dsimp only at h
    simp only [takesLeftD,decide_eq_true_eq] at v ⊢
    grind
  obtain ⟨l,u,h⟩ := lower_spec (takesLeftD x) inc (-top) top (by decide)
  let j := inputRankD x
  change -top ≤ j at l
  change j ≤ top at u
  change ∀ i, -top ≤ i → i < top → (takesLeftD x i = true ↔ j ≤ i) at h
  have lowerEnd : dyadicD (wall (j-1)) ≤ ratLineD (K:=K) x ∧
      (ratLineD (K:=K) x = dyadicD (wall (j-1)) → j%2 = 0) := by
    by_cases edge : j = -top
    · rw [edge]; grind
    have m : ¬ takesLeftD x (j-1) = true := by
      intro z
      have := (h (j-1) (by omega) (by omega)).mp z
      omega
    rw [takes_leftD (K:=K)] at m
    have parity : (j-1)%2 = 0 ∨ j%2 = 0 := by omega
    grind
  have upperEnd : ratLineD (K:=K) x ≤ dyadicD (wall j) ∧
      (ratLineD (K:=K) x = dyadicD (wall j) → j%2 = 0) := by
    by_cases edge : j = top
    · rw [edge]; grind
    have m := (h j l (by omega)).mpr (by omega)
    rw [takes_leftD (K:=K)] at m
    grind
  simp only [AtRankD,InAxis,wallAxisD,mesh_predD,mesh_wallD]
  exact ⟨lowerEnd.1,upperEnd.1,lowerEnd.2,upperEnd.2⟩

def guardTestD (s : Stmt) (hd : 0 < Dim s) (x : Point (Dim s)) : Bool :=
  (List.range s.words.size).any fun w => decide (∀ i : Fin (Dim s), i.val ≠ 0 →
    (s.words[w]![i.val-1]!).has (plus (q (x i)+q (x ⟨0,hd⟩))))

theorem guardTest_specD (s : Stmt) (hd : 0 < Dim s) (x : Point (Dim s)) :
    guardTestD s hd x = true ↔ GuardD s hd x := by
  simp only [guardTestD,List.any_eq_true,List.mem_range,decide_eq_true_eq,GuardD]

def sceneTestD (D : DenQ) (g : Scene s) (x : VecD Rat (Dim s)) : Bool :=
  decide (∀ i, tickRatD D (g.l i) ≤ x i ∧ x i ≤ tickRatD D (g.h i)) &&
    if hd : 0 < Dim s then guardTestD s hd (fun i => inputRankD (x i)) else false

theorem scene_realizesD (ok : SceneFiniteD D g) :
    RealizesD (sceneTestD D g) (RegionQ (K:=K) D g) := by
  intro x
  have box : (∀ i, tickRatD D (g.l i) ≤ x i ∧ x i ≤ tickRatD D (g.h i)) ↔
      (∀ i, valQ D (g.l i) ≤ embedPointD (K:=K) x i ∧ embedPointD (K:=K) x i ≤ valQ D (g.h i)) := by
    simp only [tickRatD,embedPointD,← rat_valD,rationalLineD.order]
  simp only [sceneTestD,Bool.and_eq_true,decide_eq_true_eq,box,RegionQ]
  have rank (b : ∀ i, valQ D (g.l i) ≤ embedPointD (K:=K) x i ∧
      embedPointD (K:=K) x i ≤ valQ D (g.h i)) :
      RankedD dyadicD (embedPointD (K:=K) x) (fun i => inputRankD (x i)) := by
    intro i
    have a := val_order (K:=K) D _ _ (ok i).1
    have z := val_order (K:=K) D _ _ (ok i).2.2
    rw [vw] at a z
    have := b i
    unfold embedPointD at *
    exact input_rankD (x i) (by grind) (by grind)
  constructor
  · rintro ⟨b,h⟩
    split at h
    · rename_i hd
      exact ⟨b,hd,_,rank b,(guardTest_specD _ _ _).mp h⟩
    contradiction
  rintro ⟨b,hd,u,k,guard⟩
  have eq : (fun i => inputRankD (x i)) = u := by
    funext i
    have a := rank_orderD (axis_orderD dyadic_orderD) (rank b i) (k i) (by grind)
    have z := rank_orderD (axis_orderD dyadic_orderD) (k i) (rank b i) (by grind)
    dsimp only at a z
    omega
  rw [dite_eq_left hd,eq,guardTest_specD]
  exact ⟨b,guard⟩

theorem scene_candidatesD (complete : CompleteD K) (hd : 0 < Dim s)
    (ok : SceneFiniteD D g)
    (start : ArcD (RegionQ (K:=K) D g) (lift D g.p) (lift D g.b)) :
    ∃ r ∈ computeCandidatesD (sceneCutsD D g) (sceneTestD D g) (pinsRatD D g.p) (pinsRatD D g.b),
      CriticalD (RegionQ (K:=K) D g) (lift D g.p) (lift D g.b) (ratLineD r) := by
  rw [← embed_pinD,← embed_pinD] at start ⊢
  exact computed_candidatesD complete hd (scene_boundedD D g) (scene_onGridD ok)
    (scene_realizesD ok) start

end RN
