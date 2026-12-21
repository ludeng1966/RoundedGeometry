import SliceStar

/-! At most two axis choices, at most eight star tests. Only physical
input ranks near the two probes are inspected. -/
open Lean.Grind Std RN Unified
namespace Wiring.Phase.Guards.Front
open Unified.Rails.Endpoint Wiring.RealAxis
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
variable {I : Instance} {F : Rank.Format} {σ : Bool}
open Wiring.Frame
variable {x : Rat} {v : VecD Int 3} {b : Bool} {i : Int}

def pin (I : Instance) (b : Bool) := if b then I.target else I.source
def point (K : Type) [Field K] (I : Instance) (b : Bool) := embedPointD (K:=K) (pin I b)
def home (I : Instance) (b : Bool) : VecD Int 3 :=
  fun t => quickIndex (fmt I) (pin I b t)

theorem pin_data (ok : I.Legal) (b : Bool) (t : Fin 3) :
    I.body.lo t ≤ pin I b t ∧ pin I b t ≤ I.body.hi t ∧
    Unified.Inside (fmt I) (pin I b t) := by
  obtain ⟨F,a,_,g⟩ := ok
  rw [show fmt I = F from a 0]
  have m := g t
  cases b <;> simp only [pin,↓reduceIte,Bool.false_eq_true] <;>
    unfold Unified.Inside at * <;> grind

theorem pin_frame (ok : I.Legal) (b : Bool) : frame I false (point K I b) := by
  intro t
  have m := pin_data ok b t
  exact ⟨(rationalLineD.order ..).mpr m.1,(rationalLineD.order ..).mpr m.2.1⟩

theorem pin_cell (ok : I.Legal) (b : Bool) (t : Fin 3) :
    Cell (unitOf K (fmt I)) (fmt I) (home I b t) (point K I b t) := by
  unfold home
  rw [quick_eq]
  exact (extended_iff ((inside_iff _ _).mp (pin_data ok b t).2.2)).mp rfl

def choices (F : Rank.Format) (x : Rat) :=
  let i := quickIndex F x
  if x = Unified.cut F (i-1) then [i,i-1]
  else if x = Unified.cut F i then [i,i+1] else [i]

theorem choices_size (F : Rank.Format) (x : Rat) :
    (choices F x).length ≤ 2 := by
  unfold choices; dsimp only; split <;> (try split) <;> simp

theorem choices_iff (a : Unified.Inside F x) :
    i ∈ choices F x ↔ Unified.cut F (i-1) ≤ x ∧ x ≤ Unified.cut F i := by
  let j := quickIndex F x
  have m := (extended_iff (K:=Rat) ((inside_iff _ _).mp a)).mp rfl
  rw [real_cell,left_iff,left_iff,← quick_eq] at m
  have l : Unified.cut F (j-1) ≤ x ∧ x ≤ Unified.cut F j := by unfold j; grind
  have u := cut_strict F (show j-1 < j by omega)
  have t := cut_strict F (show j-1-1 < j-1 by omega)
  have v := cut_strict F (show j < j+1 by omega)
  have e : choices F x = if x = Unified.cut F (j-1) then [j,j-1]
      else if x = Unified.cut F j then [j,j+1] else [j] := rfl
  rw [e]
  by_cases h : i < j-1
  · have := cut_strict F h
    split <;> (try split) <;> simp <;> grind
  by_cases g : j+1 < i
  · have := cut_strict F (show j<i-1 by omega)
    split <;> (try split) <;> simp <;> grind
  rcases (show i=j ∨ i=j-1 ∨ i=j+1 by omega) with rfl|rfl|rfl
  all_goals split <;> (try split) <;> simp <;> grind

def star (I : Instance) (b : Bool) : List (VecD Int 3) :=
  let A := fun t => choices (fmt I) (pin I b t)
  (A 0).flatMap fun k => (A 1).flatMap fun x => (A 2).map fun z => triple k x z

theorem triple_eta {α : Type} (v : VecD α 3) : triple (v 0) (v 1) (v 2) = v := by
  funext i
  exact each (P:=fun j => triple (v 0) (v 1) (v 2) j = v j) rfl rfl rfl i

theorem star_mem (ok : I.Legal) (b : Bool) (v : VecD Int 3) :
    v ∈ star I b ↔ incidentRank I (point K I b) v := by
  let P := fun t => v t ∈ choices (fmt I) (pin I b t)
  have eq : (∀ t, P t) ↔ incidentRank I (point K I b) v := by
    apply forall_congr'
    intro t
    simp only [P,point,embedPointD,← lift_cut,rationalLineD.order]
    exact choices_iff (pin_data ok b t).2.2
  rw [← eq]
  constructor
  · intro h
    obtain ⟨k,l,a⟩ := List.mem_flatMap.mp h
    obtain ⟨x,m,c⟩ := List.mem_flatMap.mp a
    obtain ⟨z,r,rfl⟩ := List.mem_map.mp c
    exact each l m r
  intro h
  exact List.mem_flatMap.mpr ⟨v 0,h 0,List.mem_flatMap.mpr ⟨v 1,h 1,
    List.mem_map.mpr ⟨v 2,h 2,triple_eta _⟩⟩⟩

def gateTest (I : Instance) (t : Fin 3) (u : Unified.Gate 3) (v : VecD Int 3) : Bool :=
  let y := tick (fmt I) (v 0)
  decide (rankAt (fmt I) (lo (box I t) u.lo) y ≤ v t ∧ v t ≤ rankAt (fmt I) (hi (box I t) u.hi) y)

def model (I : Instance) (v : VecD Int 3) :=
  (List.finRange I.body.words.length).any fun i =>
    gateTest I 1 (gates I i).1 v && gateTest I 2 (gates I i).2 v

theorem model_iff (ok : I.Legal) (v : VecD Int 3) : model I v ↔ acceptedRank I v := by
  simp only [model,List.any_eq_true,List.mem_finRange,true_and,Bool.and_eq_true,gateTest,
    decide_eq_true_eq]
  constructor
  · rintro ⟨i,a,b⟩
    exact ⟨_,_,gate_pair ok i,a,b⟩
  rintro ⟨u,w,h,l,r⟩
  obtain ⟨i,e⟩ := gate_row h
  exact ⟨i,by rw [e]; exact ⟨l,r⟩⟩

def pinOK (I : Instance) (σ b : Bool) : Bool :=
  if σ then
    decide (∀ t, I.body.lo t < pin I b t ∧ pin I b t < I.body.hi t) &&
    (star I b).all (model I)
  else model I (home I b)

theorem pin_iff (ok : I.Legal) (σ b : Bool) : pinOK I σ b ↔ tracks I σ (point K I b) := by
  unfold tracks
  cases σ
  · rw [Margin.zero_original,region_rank ok (pin_frame ok b) (pin_cell ok b)]
    exact model_iff ok _
  rw [Margin.zero_inside,star_iff ok]
  simp only [pinOK,↓reduceIte,frame,window,point,embedPointD,rat_ltD,
    Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,model_iff ok]
  exact and_congr_right fun _ => forall_congr' fun v => imp_congr (star_mem (K:=K) ok b v) Iff.rfl

end Wiring.Phase.Guards.Front
