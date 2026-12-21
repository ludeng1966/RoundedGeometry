import SlicePins
import SliceRun

/-! Concrete graph. A probe is a genuine node precisely when its test
succeeds. On the interior track it attaches to every live tile whose
closed hull contains it, including both sides of an anchor wall. -/
open Lean.Grind Std RN Unified
namespace Wiring.Phase.Guards.Front
open Unified.Rails.Endpoint Wiring.RealAxis
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
variable {I : Instance} {F : Rank.Format} {σ : Bool}
open Wiring.Phase.Slices
abbrev Vertex (I : Instance) := Node (Row I)
abbrev Boundary (I : Instance) := Slices.Port (Row I)
variable {a u : Tag I} {b : Bool} {x y : Vertex I}

def present (I : Instance) (σ : Bool) : Vertex I → Prop
  | .inl p => pinOK I σ p
  | .inr t => t.1 ≤ H I ∧ up I σ t

def belongs (I : Instance) (σ b : Bool) (a : Tag I) : Bool :=
  if σ then decide (∀ t, Unified.cut (fmt I) ((brick I a t).a-1) ≤ pin I b t ∧
    pin I b t ≤ Unified.cut (fmt I) (brick I a t).b)
  else decide (∀ t, (brick I a t).has (home I b t))

def connects (I : Instance) (σ : Bool) : Vertex I → Vertex I → Bool
  | .inl p, .inl q => p == q
  | .inl p, .inr a => belongs I σ p a
  | .inr a, .inl p => belongs I σ p a
  | .inr a, .inr u => touch σ (brick I a) (brick I u)

theorem reflexive_tile {d : Nat} {B : RN.Box d} (h : liveND B) (σ : Bool) :
    touch σ B B := by
  rw [touch_spec]
  have ov (t) : overlap (B t) (B t) := by
    simp [overlap,show (B t).a ≤ (B t).b from h t]
  unfold contactP
  split
  · refine ⟨?_,fun t _ bad => False.elim (bad (ov t))⟩
    intro t
    have := h t
    simp only [near,Bool.and_eq_true,decide_eq_true_eq,Seg.live] at *
    omega
  exact .inl fun t => by simp [owns,ov t]

theorem step_near {a u : Tag I} (h : touch σ (brick I a) (brick I u)) :
    a.1 ≤ u.1+1 ∧ u.1 ≤ a.1+1 := by
  have m := (touch_spec ..).mp h
  have n : near (brick I a 0) (brick I u 0) ∨ owns (brick I a 0) (brick I u 0) ∨
      owns (brick I u 0) (brick I a 0) := by
    unfold contactP at m
    split at m
    · exact .inl (m.1 0)
    exact .inr (m.imp (fun t => t 0) (fun t => t 0))
  change near ⟨kRank I a.1,kRank I a.1⟩ ⟨kRank I u.1,kRank I u.1⟩ ∨
    owns ⟨kRank I a.1,kRank I a.1⟩ ⟨kRank I u.1,kRank I u.1⟩ ∨
    owns ⟨kRank I u.1,kRank I u.1⟩ ⟨kRank I a.1,kRank I a.1⟩ at n
  simp only [near,owns,overlap,rank_def,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at n
  grind

def network (I : Instance) (σ : Bool) : Net (Row I) where
  live := present I σ
  edge x y := connects I σ x y
  loop := by
    rintro (p|a) h
    · simp [connects]
    exact reflexive_tile (tile_width (I:=I) (σ:=σ) ⟨a,h⟩) σ
  step := fun i j r s => step_near (a:=(i,r)) (u:=(j,s))

def lengthY (I : Instance) := max 1 (H I)

theorem full_span (I : Instance) (σ : Bool) :
    (network I σ).span 0 (lengthY I) = present I σ := by
  funext x
  apply propext
  refine ⟨And.left,fun m => ⟨m,?_⟩⟩
  rcases x with b|⟨j,r⟩
  · trivial
  have h : j ≤ H I := m.1
  change (0:Nat) ≤ (j:Int) ∧ (j:Int) ≤ ((lengthY I):Int)
  unfold lengthY; omega

abbrev routes (I : Instance) (σ : Bool) := Wiring.Walk (network I σ).edge (present I σ)

theorem belongs_in (ok : I.Legal) (b : Bool) (a : Tag I) :
    belongs I false b a ↔ RealBox (mesh3 K I) (brick I a) (point K I b) := by
  simp only [belongs,Bool.false_eq_true,↓reduceIte,decide_eq_true_eq,Seg.has,Bool.and_eq_true,
    RealBox,mesh3,in_mesh]
  apply forall_congr'
  intro t
  constructor
  · intro h
    exact ⟨_,h.1,h.2,pin_cell ok b t⟩
  rintro ⟨i,l,u,m⟩
  have e := RealAxis.unique (Unified.unit_pos _) m (pin_cell ok b t)
  rw [← e]; exact ⟨l,u⟩

theorem belongs_hull (I : Instance) (b : Bool) (a : Tag I) :
    belongs I true b a ↔ HullD (mesh3 K I) (brick I a) (point K I b) := by
  simp only [belongs,↓reduceIte,decide_eq_true_eq,HullD,mesh3,mesh_left,mesh_right,← lift_cut,
    point,embedPointD,rationalLineD.order]

theorem attaches (ok : I.Legal) (h : belongs I σ b a) :
    HullD (mesh3 K I) (brick I a) (point K I b) := by
  cases σ
  · have m := (belongs_in (K:=K) ok b a).mp h
    exact fun t => ⟨(m t).1,(m t).2.1⟩
  exact (belongs_hull _ _ _).mp h

theorem attached (ok : I.Legal) (h : RealBox (mesh3 K I) (brick I a) (point K I b)) :
    belongs I σ b a := by
  cases σ
  · exact (belongs_in ok b a).mpr h
  exact (belongs_hull (K:=K) _ _ _).mpr fun t => ⟨(h t).1,(h t).2.1⟩

theorem attached_mark (ok : I.Legal) (h : belongs I σ b a) :
    a.1 ∈ (extract I).marks := by
  have t := attaches (K:=Rat) ok h 0
  change mesh Rat (fmt I) (2*kRank I a.1-1) ≤ ratLineD (K:=Rat) (pin I b 0) ∧
      ratLineD (K:=Rat) (pin I b 0) ≤ mesh Rat (fmt I) (2*kRank I a.1+1) at t
  rw [mesh_left,mesh_right,← lift_cut,← lift_cut,rationalLineD.order,rationalLineD.order] at t
  have m := pin_marks ok (p:=pin I b 0) (by cases b <;> simp [pin]) t.1 t.2
  rw [show (kRank I a.1-start I 0).toNat = a.1 by simp [kRank,Input.anchor,extract]; omega] at m
  exact m

end Wiring.Phase.Guards.Front
