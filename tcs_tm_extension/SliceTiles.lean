import SliceAxes

/-! Rows are indexed by position, so even equal guards have distinct
ports. Slice numbers are offsets from the first clipped anchor rank. -/
open Lean.Grind Std RN Unified
namespace Wiring.Phase.Guards.Front
open Unified.Rails.Endpoint Wiring.RealAxis
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
variable {I : Instance} {F : Rank.Format} {σ : Bool}
open Wiring.Frame
abbrev Row (I : Instance) := Fin I.body.words.length
abbrev Tag (I : Instance) := Nat × Row I

def gates (I : Instance) (u : Row I) : Unified.Gate 3 × Unified.Gate 3 :=
  match I.body.words[u.val] with
  | [v,w] => (v,w)
  | _ => (⟨0,1,fmt I,0,0⟩,⟨0,2,fmt I,0,0⟩)

theorem gate_pair (ok : I.Legal) (u : Row I) :
    [(gates I u).1,(gates I u).2] ∈ I.body.words := by
  have h : I.body.words[u.val] ∈ I.body.words := List.getElem_mem u.isLt
  obtain ⟨v,w,e,_⟩ := (legal_parts ok).2.1 _ h
  rw [e] at h
  simpa only [gates,e] using h

theorem gate_row {v w : Unified.Gate 3} (h : [v,w] ∈ I.body.words) :
    ∃ u : Row I, gates I u = (v,w) := by
  obtain ⟨i,l,e⟩ := List.getElem_of_mem h
  exact ⟨⟨i,l⟩,by simp [gates,e]⟩

def kRank (I : Instance) (j : Nat) := (extract I).anchor j

theorem rank_def (I : Instance) (j : Nat) : kRank I j = (box I 0).a + (j:Int) := rfl

theorem anchor_ok {j : Nat} (h : j ≤ H I) :
    (box I 0).a ≤ kRank I j ∧ kRank I j ≤ (box I 0).b := by
  have := (box I 0).valid
  rw [rank_def]; unfold H at h; omega

theorem rank_loc {k : Int} (h : (box I 0).a ≤ k ∧ k ≤ (box I 0).b) :
    ∃ j, j ≤ H I ∧ kRank I j = k := by
  refine ⟨(k-(box I 0).a).toNat,?_,?_⟩
  · unfold H; omega
  rw [rank_def]; omega

def targetSeg (I : Instance) (j : Nat) (t : Fin 3) (u : Unified.Gate 3) : Seg :=
  let y := tick (fmt I) (kRank I j)
  ⟨rankAt (fmt I) (lo (box I t) u.lo) y,rankAt (fmt I) (hi (box I t) u.hi) y⟩

def brick (I : Instance) (a : Tag I) : RN.Box 3 :=
  triple ⟨kRank I a.1,kRank I a.1⟩
    (targetSeg I a.1 1 (gates I a.2).1) (targetSeg I a.1 2 (gates I a.2).2)

theorem target_bounds (I : Instance) (j : Nat) (t : Fin 3) (u : Unified.Gate 3) :
    boundedAxis I t (targetSeg I j t u) := by
  let y := tick (fmt I) (kRank I j)
  have a := (locate_ok (fmt I) (lo (box I t) u.lo) y).2.1
  have b := (locate_ok (fmt I) (hi (box I t) u.hi) y).2.2.1
  simp only [boundedAxis,targetSeg,rankAt,lo,hi,y,Bool.toNat_true,Bool.toNat_false] at *
  omega

theorem brick_bounds {a : Tag I} (h : a.1 ≤ H I) (t : Fin 3) :
    boundedAxis I t (brick I a t) :=
  each (P:=fun t => boundedAxis I t (brick I a t)) (anchor_ok h)
    (target_bounds I a.1 1 (gates I a.2).1) (target_bounds I a.1 2 (gates I a.2).2) t

def up (I : Instance) (σ : Bool) (a : Tag I) : Bool :=
  (List.finRange 3).all fun t => bandOK I t σ (brick I a t)

theorem up_iff {a : Tag I} : up I σ a ↔ ∀ t, bandOK I t σ (brick I a t) := by
  simp [up,List.all_eq_true]

abbrev Tile (I : Instance) (σ : Bool) := {a : Tag I // a.1 ≤ H I ∧ up I σ a = true}
def shape (I : Instance) (σ : Bool) (i : Tile I σ) := brick I i.val

def mesh3 (K : Type) [Field K] (I : Instance) (_ : Fin 3) := mesh K (fmt I)
def frame (I : Instance) (σ : Bool) (x : VecD K 3) := ∀ t, window I t σ (x t)
def tracks (I : Instance) (σ : Bool) := Margin.Erode I.body.Region (K:=K) σ 0

theorem frame_rect (I : Instance) (σ : Bool) : RectD (frame (K:=K) I σ) := by
  intro x y a b z m t
  have := a t; have := b t; have := m t
  cases σ <;> simp only [window,↓reduceIte,Bool.false_eq_true] at * <;> grind

theorem tile_width (i : Tile I σ) : liveND (shape I σ i) :=
  fun t => band_order (up_iff.mp i.property.2 t)

theorem choose_anchor (ok : I.Legal) (i : Tile I σ) :
    ∃ p : VecD K 3, frame I σ p ∧ AnchorD (mesh3 K I) (shape I σ i) σ p := by
  have h (t : Fin 3) := band_point (K:=K) ok (brick_bounds i.property.1 t) (up_iff.mp i.property.2 t)
  refine ⟨fun t => Classical.choose (h t),fun t => (Classical.choose_spec (h t)).1,?_⟩
  cases σ <;> exact fun t => (Classical.choose_spec (h t)).2

theorem finite_tiles (I : Instance) (σ : Bool) : FiniteOn (fun _ : Tile I σ => True) := by
  let all : List (Tag I) := (List.range (H I+1)).flatMap fun j =>
    (List.finRange I.body.words.length).map fun r => (j,r)
  let make (a : Tag I) : Option (Tile I σ) :=
    if h : a.1 ≤ H I ∧ up I σ a = true then some ⟨a,h⟩ else none
  refine ⟨all.filterMap make,?_⟩
  rintro ⟨⟨j,r⟩,m⟩ _
  apply List.mem_filterMap.mpr
  refine ⟨(j,r),List.mem_flatMap.mpr ⟨j,List.mem_range.mpr (Nat.lt_succ_of_le m.1),?_⟩,?_⟩
  · exact List.mem_map.mpr ⟨r,List.mem_finRange r,rfl⟩
  exact dite_eq_left m

theorem atlas (ok : I.Legal) (σ : Bool) :
    ∃ c, Slices.Atlas (frame I σ) (mesh3 K I) (shape I σ) σ c := by
  refine ⟨fun i => Classical.choose (choose_anchor ok i),
    fun _ _ _ h => mesh_strict _ h,tile_width,finite_tiles I σ,frame_rect I σ,?_⟩
  exact fun i => Classical.choose_spec (choose_anchor ok i)

end Wiring.Phase.Guards.Front
