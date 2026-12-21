import PhaseEndpointSearch
import SliceCache

/-! All wall information needed by a seam is precomputed. Even on
the interior track it suffices to compare rank lists of length at
most two with integer segments. Equality at either wall is allowed. -/
open Lean.Grind Std RN open Unified
namespace Wiring.Phase.Guards.Front.Cost
open Unified.Rails.Endpoint Unified.Rails.Endpoint.Upper
open Wiring.Phase.Slices
variable {I : Instance} {s : Bits.Stream} {n : Nat} {σ : Bool} {F : Rank.Format}
open Wiring.RealAxis
variable {x : Rat} {b : Bool} {r : Seg} {u : Tag I} {i j : Int}

theorem cut_le (F : Rank.Format) (u : i ≤ j) :
    Unified.cut F i ≤ Unified.cut F j := by
  rcases (show i=j ∨ i<j by omega) with rfl|h
  · exact le_refl _
  exact le_of_lt (cut_strict F h)

theorem rounded_hull (a : Unified.Inside F x) :
    Unified.cut F (quickIndex F x-1) ≤ x ∧ x ≤ Unified.cut F (quickIndex F x) := by
  apply (choices_iff a).mp
  unfold choices
  dsimp only
  split <;> (try split) <;> simp

theorem choices_hit (a : Unified.Inside F x) (ord : r.live) :
    (choices F x).any r.has ↔ Unified.cut F (r.a-1) ≤ x ∧ x ≤ Unified.cut F r.b := by
  simp only [List.any_eq_true,Seg.has,Bool.and_eq_true,decide_eq_true_eq,choices_iff a]
  constructor
  · rintro ⟨i,⟨l,h⟩,s,t⟩
    have := cut_le F (show r.a-1 ≤ i-1 by omega)
    have := cut_le F t
    grind
  rintro ⟨l,h⟩
  let m := quickIndex F x
  have v : Unified.cut F (m-1) ≤ x ∧ x ≤ Unified.cut F m := rounded_hull a
  change r.a ≤ r.b at ord
  by_cases e : m<r.a
  · have := cut_le F (Int.le_of_lt e)
    exact ⟨r.a,⟨l,by grind⟩,Int.le_refl _,ord⟩
  by_cases e' : r.b<m
  · have := cut_le F (show r.b-1 ≤ m-1 by omega)
    exact ⟨r.b,⟨by grind,h⟩,ord,Int.le_refl _⟩
  exact ⟨m,v,by omega,by omega⟩

def pins (I : Instance) (σ b : Bool) (t : Fin 3) : List Int :=
  if σ then choices (fmt I) (pin I b t) else [home I b t]

theorem pins_size (I : Instance) (σ b : Bool) (t : Fin 3) : (pins I σ b t).length ≤ 2 := by
  cases σ
  · simp [pins]
  exact choices_size ..

def hits (A : Fin 3 → List Int) (B : RN.Box 3) :=
  (List.finRange 3).all fun t => (A t).any (B t).has

theorem hits_ok (ok : I.Legal) (v : up I σ u) (b : Bool) :
    hits (pins I σ b) (brick I u) = belongs I σ b u := by
  apply Bool.eq_iff_iff.mpr
  cases σ
  · simp [hits,pins,belongs]
  simp only [hits,pins,belongs,↓reduceIte,List.all_eq_true,List.mem_finRange,
    true_implies,decide_eq_true_eq]
  exact forall_congr' fun t => choices_hit (pin_data ok b t).2.2 (band_order (up_iff.mp v t))

def strictPin (I : Instance) (b : Bool) :=
  decide (∀ t, I.body.lo t < pin I b t ∧ pin I b t < I.body.hi t)

def samples (I : Instance) (σ b : Bool) :=
  if σ then (if strictPin I b then star I b else []) else [home I b]

theorem samples_size (I : Instance) (σ b : Bool) :
    (samples I σ b).length ≤ 8 := by
  unfold samples
  split
  · split
    · exact star_size I b
    simp
  simp

theorem sample_in (ok : I.Legal) {v : VecD Int 3} (m : v ∈ samples I σ b) (t : Fin 3) :
    (box I t).a ≤ v t ∧ v t ≤ (box I t).b := by
  obtain ⟨a,u⟩ := endpoints (K:=Rat) ok t
  unfold samples at m
  split at m
  · split at m
    · rename_i e
      have w := (star_mem (K:=Rat) ok b v).mp m t
      have d := (decide_eq_true_eq.mp e) t
      have p : ratLineD (I.body.lo t) < point Rat I b t := (rat_ltD ..).mpr d.1
      have q : point Rat I b t < ratLineD (I.body.hi t) := (rat_ltD ..).mpr d.2
      have i := a.2; have j := u.2
      unfold Cell at i j
      constructor
      · by_cases l : v t < (box I t).a
        · have := monotone (Unified.unit_pos (K:=Rat) (fmt I)) (fmt I)
            (show v t ≤ (box I t).a-1 by omega)
          grind
        omega
      by_cases l : (box I t).b < v t
      · have := monotone (Unified.unit_pos (K:=Rat) (fmt I)) (fmt I)
          (show (box I t).b ≤ v t-1 by omega)
        grind
      omega
    contradiction
  obtain rfl := List.mem_singleton.mp m
  have d := pin_frame (K:=Rat) ok b t
  exact ⟨cell_order (Unified.unit_pos _) a.2 (pin_cell ok b t) d.1,
    cell_order (Unified.unit_pos _) (pin_cell ok b t) u.2 d.2⟩

def anchorOf (I : Instance) (v : VecD Int 3) := (v 0-(box I 0).a).toNat

theorem anchorOf_ok (ok : I.Legal) {v : VecD Int 3} (m : v ∈ samples I σ b) :
    anchorOf I v ≤ H I ∧ kRank I (anchorOf I v) = v 0 := by
  have u := sample_in ok m 0
  rw [rank_def]
  unfold H anchorOf; omega

end Wiring.Phase.Guards.Front.Cost
