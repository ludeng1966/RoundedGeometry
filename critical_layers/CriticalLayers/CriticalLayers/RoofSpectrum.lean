import CriticalLayers.RoofMotion
import CriticalLayers.CompactFamilies
import CriticalLayers.MessageCount

/-! Path and counting formulas for the two independent faces.
Every marked room can keep or lose its pin at radius three without
changing any component count, or any off-diagonal station answer. -/
open Lean.Grind Std RN Unified
namespace CriticalLayers
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
variable {d : Nat}
open Wiring
namespace Station
namespace Roof
variable {V : Type} {n : Nat} [DecidableEq V]
variable {L : Layout V (Fin 1) n 1} {G H : Net V (Fin 1)} {i j k : V}
variable {x y z : VecD K (n+1+1)} {r t u : K} {b b' : V → Bool}

open Quotients Margin

theorem pin_test (floor : G.inside = false) (n0 : 0 ≤ r)
    (L : Layout V (Fin 1) n 1) (b : V → Bool) (i : V) :
    SafeMargin (Space L G b) r (pin K L G.inside i) ↔ r < 3 ∨ r = 3 ∧ b i = true := by
  rw [window n0]
  have y : pin K L G.inside i (L.Y 0) = 6 := by simp [pin,home,floor]
  rw [y]
  constructor
  · rintro ⟨safe,cap,extra⟩
    by_cases lt : r < 3
    · exact .inl lt
    exact .inr ⟨by grind,extra (by grind) i (by simp [pin]; grind)⟩
  intro m
  refine ⟨pin_safe n0 (by grind) L G i,by grind,?_⟩
  intro eq j high
  simp only [pin,Layout.at_x] at high
  grind

theorem diagonal (floor : G.inside = false) (n0 : 0 ≤ r)
    (L : Layout V (Fin 1) n 1) (b : V → Bool) (i : V) :
    ArcD (SafeMargin (program L G b).Region r)
      (embedPointD (probe L G i)) (embedPointD (probe L G i)) ↔
      r < 3 ∨ r = 3 ∧ b i = true := by
  rw [FiltrationCode.diagonal,embed_probe,← ((shift floor L b).margin r).map]
  exact pin_test floor n0 L b i

theorem off (complete : CompleteD K) (floor : G.inside = false) (n0 : 0 ≤ r)
    (L : Layout V (Fin 1) n 1) (b : V → Bool) (ne : i ≠ j) :
    ArcD (SafeMargin (program L G b).Region r)
      (embedPointD (probe L G i)) (embedPointD (probe L G j)) ↔ Linked G r i j := by
  rw [embed_probe,embed_probe,← ((shift floor L b).margin r).arc]
  constructor
  · intro path
    exact ((station_arc complete n0 L G i j).mp (path.mono (sub n0))).2
  intro link
  have lt : r < 3 := by
    by_cases yes : r < 3
    · exact yes
    have high : rho K G.inside < r := by simp [rho,floor]; grind
    exact False.elim (ne ((upper_iff high).mp link))
  have safe (k) := (pin_test floor n0 L b k).mpr (.inl lt)
  exact (paths floor n0 (safe i) (safe j)).mpr
    ((station_arc complete n0 L G i j).mpr ⟨by grind,link⟩)

theorem count_transfer (complete : CompleteD K) (floor : G.inside = false) (n0 : 0 ≤ r)
    (L : Layout V (Fin 1) n 1) (b : V → Bool) {h : Nat} :
    Components (SafeMargin (makeProgram L G).Region r) h ↔
      Components (SafeMargin (program L G b).Region r) h :=
  ((physical L G).margin r).counts.symm.trans
    ((preserved complete floor n0 L b).counts.trans ((shift floor L b).margin r).counts)

theorem tower {σ : Perm V} (a : Rename G H σ) (floor : G.inside = false)
    (same : ∀ i, b' (σ.toFun i) = b i) (L : Layout V (Fin 1) n 1) :
    SameTower K (program L G b) (program L H b') := by
  have m : Matches (program L G b).Region (program L H b').Region
      ((L.axesPerm σ).act (U:=K)) ((L.axesPerm σ).symm.act) := by
    refine ⟨(L.axesPerm σ).isometry,?_⟩
    intro y
    obtain ⟨x,rfl⟩ : ∃ x, absolute L G x = y := ⟨_,abs_rel L G y⟩
    rw [a.absolute,region floor,region (a.form.symm.trans floor)]
    constructor
    · rintro ⟨u,v,w⟩
      refine ⟨a.local_map u,by rwa [Layout.y_move],?_⟩
      intro e i high
      rw [Layout.y_move] at e
      rw [Layout.x_move] at high
      exact (congrArg b' (σ.right i).symm).trans ((same _).trans (w e _ high))
    rintro ⟨u,v,w⟩
    have s := a.symm.local_map u
    refine ⟨((L.axesPerm σ).isometry (K:=K)).left x ▸ s,by rwa [Layout.y_move] at v,?_⟩
    intro e i high
    rw [← same]
    exact w (by rwa [Layout.y_move]) _ (by rwa [Layout.x_move,σ.left])
  exact ⟨_,m.track⟩

end Roof
end Station
end CriticalLayers
