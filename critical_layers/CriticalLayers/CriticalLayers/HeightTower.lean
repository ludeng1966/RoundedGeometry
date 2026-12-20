import CriticalLayers.OrthantAddress

/-! Attaining the fixed-height lower bound with identical geometry
up to a single global reflection for each pair of members. -/
open Lean.Grind Std RN Unified Wiring Margin Quotients
namespace CriticalLayers.Profile
open FiltrationCode Orthant
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
variable {n k : Nat} {H : Matrix K n}

theorem symmetric_sharp [DecidableLE K] [DecidableLT K] [DecidableEq K]
    (complete : CompleteD K) (g : Good H) (fits : Solver.width (messages H true) ≤ k) :
    ∃ (lo hi : VecD K (k+(n+1))) (W : CutsD K (k+(n+1)))
        (p : Fin n → VecD K (k+(n+1))) (c : VecD K (k+(n+1)) → K)
        (build : Bits n → VecD K (k+(n+1)) → Prop),
      (∀ i j, p i = p j → i=j) ∧
      (∀ B, OnGrid W (build B) ∧ (∀ x, build B x → InsideBoxD lo hi x) ∧
        FieldOf (build B) c ∧ (Realizes H B (build B) p ↔ Tests H B)) ∧
      (∀ B D, Twin (build B) (build D) c) ∧
      (∀ m : Mode, ∀ r : K, 0 ≤ r → ∃ N, ∀ B, Components (m.track (build B) r) N) ∧
      ∀ full q, CanQuery H full q build p ↔ messages H full ≤ q := by
  obtain ⟨a,s⟩ := scale_exists g.nonneg
  let A := copies H a (table (k:=k) H)
  let build := fun B => Orthant.region a A (serials H k B)
  have grids (t) : OnGrid (cuts H a) (A t) := grid H a _
  have box (t x) (h : A t x) :
      InsideBoxD (fun _ => -(4*a)) (fun _ => 4*a) x := h.1
  have shared (i j) : InteriorD (A i) = InteriorD (A j) := common ..
  obtain ⟨c,field,sym,num⟩ := tower complete s.pos (by omega) grids box shared
  have ok (B) (z : Coherent H B) : Realizes H B (build B) (marked k a) :=
    represents complete s z (retrieve g fits z)
  refine ⟨_,_,walls k a (cuts H a),marked k a,c,build,fun _ _ => distinct_marks s.pos,
    fun B => ⟨on_grid grids,fun _ => inside box,field _,?_⟩,
    fun _ _ => sym _ _,?_,?_⟩
  · exact (show Realizes H B (build B) (marked k a) ↔ Coherent H B from
      ⟨Realizes.necessary,ok B⟩).trans (tests_iff g.nonneg).symm
  · intro m r nr
    obtain ⟨N,h⟩ := num m r nr
    exact ⟨N,fun _ => h _⟩
  intro full q
  rw [messages_eq]
  exact query_iff g ok

open Solver

theorem numerical_tower (complete : CompleteD K) (R : Heights n) (good : checkHeight R = true) :
    let k := width (messages R true)
    ∃ (lo hi : VecD K (k+(n+1))) (W : CutsD K (k+(n+1)))
        (p : Fin n → VecD K (k+(n+1))) (c : VecD K (k+(n+1)) → K)
        (build : Bits n → VecD K (k+(n+1)) → Prop),
      (∀ i j, p i = p j → i=j) ∧
      (∀ B, OnGrid W (build B) ∧ (∀ x, build B x → InsideBoxD lo hi x) ∧ FieldOf (build B) c) ∧
      (∀ B D, Twin (build B) (build D) c) ∧
      (∀ m : Mode, ∀ r : K, 0 ≤ r → ∃ N, ∀ B, Components (m.track (build B) r) N) ∧
      (∀ T : Table n, heights T = R → (Exact (build (flagsOf T)) p T ↔ check T = true)) ∧
      (∀ full t, t < messages R full →
        let T := readLocal R full t
        Exact (build (flagsOf T)) p T ∧ heights T = R ∧ sendLocal T full = t) ∧
      ∀ full l, CanQuery (embed K R) full (2^l) build p ↔ width (messages R full) ≤ l := by
  classical
  have g := (checked_height R).mp good
  have size (full : Bool) : messages (embed K R) full = messages R full :=
    (messages_eq _ _).trans (embed_cost g full)
  have fits : width (messages (embed K R) true) ≤ width (messages R true) := by rw [size]; exact Nat.le_refl _
  obtain ⟨lo,hi,W,p,c,b,inj,geo,sym,num,costs⟩ := symmetric_sharp complete (embed_good g) fits
  have same (T : Table n) (h : heights T = R) : Exact (b (flagsOf T)) p T ↔ check T = true := by
    have e : actual K T = embed K R := by rw [← h]; rfl
    rw [table_iff,e,(geo _).2.2.2,← e,lift_tests,check_iff]
    rfl
  refine ⟨lo,hi,W,p,c,b,inj,fun B => ⟨(geo B).1,(geo B).2.1,(geo B).2.2.1⟩,
    sym,num,same,?_,?_⟩
  · intro full t l
    obtain ⟨ok,h,z⟩ := local_inverse g l
    exact ⟨(same _ h).mpr ok,h,z⟩
  intro full l
  rw [costs,size,width_iff]

end CriticalLayers.Profile
