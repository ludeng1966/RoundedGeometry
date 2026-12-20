import CriticalLayers.AdaptiveCorrect

/-! The printed, finite integer gives the exact cost over general
grids, including all radii. One grid and clearance field witness all
the tables decoded from this height matrix, in both reading modes. -/
open Lean.Grind Std RN
namespace CriticalLayers.Profile
open Station FiltrationCode
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
variable {n : Nat} {H : Matrix K n} {B : Bits n} {i j k : Fin n} {r : K} {full : Bool}


open Solver

theorem complete_family (complete : CompleteD K) (R : Heights n)
    (good : checkHeight R = true) :
    ∃ (lo hi : VecD K (n+1)) (W : CutsD K (n+1)) (p : Fin n → VecD K (n+1))
        (c : VecD K (n+1) → K) (build : Bits n → VecD K (n+1) → Prop),
      (∀ i j, p i = p j → i=j) ∧
      (∀ B, OnGrid W (build B) ∧ (∀ x, build B x → InsideBoxD lo hi x) ∧ FieldOf (build B) c) ∧
      (∀ T : Table n, heights T = R →
        (Exact (build (flagsOf T)) p T ↔ check T = true)) ∧
      (∀ full t, t < messages R full →
        let T := readLocal R full t
        Exact (build (flagsOf T)) p T ∧ heights T = R ∧ sendLocal T full = t) ∧
      ∀ full k, CanQuery (embed K R) full (2^k) build p ↔ width (messages R full) ≤ k := by
  classical
  have g := (checked_height R).mp good
  obtain ⟨lo,hi,W,p,c,build,inj,geo,costs⟩ := sharp (embed_good (K:=K) g) complete
  have same (T : Table n) (h : heights T = R) :
      Exact (build (flagsOf T)) p T ↔ check T = true := by
    have e : actual K T = embed K R := by rw [← h]; rfl
    rw [table_iff,e,(geo _).2.2.2,← e,lift_tests,check_iff]
    rfl
  refine ⟨lo,hi,W,p,c,build,inj,fun B =>
    ⟨(geo B).1,(geo B).2.1,(geo B).2.2.1⟩,same,?_,?_⟩
  · intro full t l
    obtain ⟨ok,h,z⟩ := local_inverse g l
    exact ⟨(same _ h).mpr ok,h,z⟩
  intro full k
  rw [costs,embed_cost g,width_iff]

theorem adaptive (complete : CompleteD K) (R : Heights n)
    (good : checkHeight R = true) (full : Bool) (k : Nat) :
    messages R full ≤ alphabetSize n full ∧
    (CanRecover R full (2^k) ↔ width (messages R full) ≤ k) ∧
    (∀ T : Table n, check T = true → heights T = R →
      sendLocal T full < messages R full ∧
        ∀ i j, (full=true ∨ i≠j) → readLocal R full (sendLocal T full) i j = T i j) ∧
    (∀ t, t < messages R full →
      let T := readLocal R full t
      check T = true ∧ heights T = R ∧ sendLocal T full = t) := by
  classical
  have g := (checked_height R).mp good
  refine ⟨?_,sharp_width g _ _,?_,fun _ => local_inverse g⟩
  · rw [← embed_cost (K:=K) g]
    exact bound (embed_good g) complete full
  intro T h z
  rw [← z]
  exact local_codec h full

end CriticalLayers.Profile
