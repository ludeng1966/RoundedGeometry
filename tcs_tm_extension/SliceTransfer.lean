import SliceNet

/-! Realize a live section by an anchor in it and a live probe by its
own physical point. The two sorts of nodes then share the same route
and component relation, even when pins coincide. -/
open Lean.Grind Std RN Unified
namespace Wiring.Phase.Guards.Front
open Unified.Rails.Endpoint Wiring.RealAxis
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
variable {I : Instance} {F : Rank.Format} {σ : Bool}
open Wiring.Phase.Slices
variable {c : Tile I σ → VecD K 3} {x y : Vertex I}
variable {p q : VecD K 3} {i j : Tile I σ}

abbrev Chart (I : Instance) (σ : Bool) (c : Tile I σ → VecD K 3) :=
  Slices.Atlas (frame I σ) (mesh3 K I) (shape I σ) σ c

def realize (I : Instance) (σ : Bool) (c : Tile I σ → VecD K 3) : Vertex I → VecD K 3
  | .inl b => point K I b
  | .inr a => if h : a.1 ≤ H I ∧ up I σ a = true then c ⟨a,h⟩ else fun _ => 0

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] in
theorem at_tile (c : Tile I σ → VecD K 3) (i : Tile I σ) :
    realize I σ c (.inr i.val) = c i :=
  dite_eq_left i.property

theorem tile_link (ok : I.Legal) (complete : CompleteD K) (A : Chart I σ c)
    (a : tracks I σ p) (b : tracks I σ q)
    (l : HullD (mesh3 K I) (shape I σ i) p) (r : HullD (mesh3 K I) (shape I σ j) q) :
    SameComponentD (tracks I σ) p q ↔
      Wiring.Walk (adjacent (shape I σ) σ) (fun _ => True) i j := by
  rw [track_poly complete,track_eq ok]
  rw [track_eq ok] at a b
  exact A.link complete a b l r

theorem anchor_hull (A : Chart I σ c) (i : Tile I σ) :
    HullD (mesh3 K I) (shape I σ i) (c i) :=
  fun t => ⟨((A.on_tile i).2 t).1,((A.on_tile i).2 t).2.1⟩

theorem anchor_valid (ok : I.Legal) (A : Chart I σ c) (i : Tile I σ) :
    tracks I σ (c i) := by
  rw [track_eq ok]; exact (A.on_tile i).1

theorem realized (ok : I.Legal) (A : Chart I σ c) (h : present I σ x) :
    tracks I σ (realize I σ c x) := by
  rcases x with b|a
  · exact (pin_iff ok σ b).mp h
  let i : Tile I σ := ⟨a,h⟩
  rw [at_tile c i]
  exact anchor_valid ok A _

theorem probe_access (ok : I.Legal) (complete : CompleteD K) (A : Chart I σ c)
    {b : Bool} (u : pinOK I σ b) (i : Tile I σ) (m : belongs I σ b i.val) :
    SameComponentD (tracks I σ) (point K I b) (c i) :=
  (tile_link ok complete A ((pin_iff ok σ b).mp u) (anchor_valid ok A i)
    (i:=i) (attaches ok m) (anchor_hull A i)).mpr (.point trivial)

theorem routes_sound (ok : I.Legal) (complete : CompleteD K) (A : Chart I σ c)
    (w : routes I σ x y) :
    SameComponentD (tracks I σ) (realize I σ c x) (realize I σ c y) := by
  induction w with
  | point h => exact (Margin.componentClasses _).refl _ (realized ok A h)
  | @step x y h m e =>
    rcases x with p|a <;> rcases y with q|u
    · have z : p=q := eq_of_beq e
      subst q
      exact (Margin.componentClasses _).refl _ (realized ok A h)
    · let j : Tile I σ := ⟨u,m⟩
      rw [at_tile c j]
      exact probe_access ok complete A h j e
    · let i : Tile I σ := ⟨a,h⟩
      rw [at_tile c i]
      exact (probe_access ok complete A m i e).flipped
    let i : Tile I σ := ⟨a,h⟩
    let j : Tile I σ := ⟨u,m⟩
    rw [at_tile c i,at_tile c j]
    exact (tile_link ok complete A (anchor_valid ok A i) (anchor_valid ok A j)
      (anchor_hull A i) (anchor_hull A j)).mpr (.step trivial trivial e)
  | rev _ ih => exact ih.flipped
  | join _ _ a b => exact a.trans b

theorem tile_cover (ok : I.Legal) (h : tracks I σ p) :
    ∃ i, RealBox (mesh3 K I) (shape I σ i) p := by
  rw [track_eq ok] at h
  cases σ
  · exact h.2
  exact (metricD K 3).centre p _ h.2

theorem access (ok : I.Legal) (A : Chart I σ c) (a : present I σ x) :
    ∃ i : Tile I σ, routes I σ x (.inr i.val) ∧
      HullD (mesh3 K I) (shape I σ i) (realize I σ c x) := by
  rcases x with b|u
  · obtain ⟨i,h⟩ := tile_cover ok (realized ok A a)
    exact ⟨i,.step a i.property (attached ok h),fun t => ⟨(h t).1,(h t).2.1⟩⟩
  let i : Tile I σ := ⟨u,a⟩
  exact ⟨i,.point a,by rw [at_tile c i]; exact anchor_hull A i⟩

theorem routes_iff (ok : I.Legal) (complete : CompleteD K) (A : Chart I σ c)
    (a : present I σ x) (b : present I σ y) :
    SameComponentD (tracks I σ) (realize I σ c x) (realize I σ c y) ↔ routes I σ x y := by
  refine ⟨?_,routes_sound ok complete A⟩
  intro h
  obtain ⟨i,l,u⟩ := access ok A a
  obtain ⟨j,r,v⟩ := access ok A b
  have w := (tile_link ok complete A h.ends.1 h.ends.2 u v).mp h
  have g : routes I σ (.inr i.val) (.inr j.val) :=
    w.map (G:=(network I σ).edge) (U:=present I σ) (fun k => Sum.inr k.val) (fun k _ => k.property)
      (fun k t _ _ e => .step k.property t.property e)
  exact l.join (g.join r.rev)

theorem root_geometry (ok : I.Legal) (complete : CompleteD K) (σ : Bool) {n : Nat}
    (h : Wiring.Count (present I σ) (routes I σ) n) :
    Margin.Components (tracks (K:=K) I σ) n ∧
    (routes I σ (.inl false) (.inl true) ↔ SameComponentD (tracks I σ)
      (embedPointD (K:=K) I.source) (embedPointD I.target)) := by
  obtain ⟨c,A⟩ := atlas (K:=K) ok σ
  constructor
  · refine h.transport (Margin.componentClasses _) (realize I σ c)
      (fun _ => realized ok A) (fun _ _ => routes_iff ok complete A) ?_
    intro z m
    obtain ⟨i,l⟩ := tile_cover ok m
    refine ⟨.inr i.val,i.property,?_⟩
    rw [at_tile c i]
    exact (tile_link ok complete A m (anchor_valid ok A i) (i:=i)
      (fun t => ⟨(l t).1,(l t).2.1⟩) (anchor_hull A i)).mpr (.point trivial)
  refine ⟨fun w => routes_sound ok complete A w,fun e => ?_⟩
  exact (routes_iff ok complete A (x:=.inl false) (y:=.inl true)
    ((pin_iff (K:=K) ok _ false).mpr e.ends.1)
    ((pin_iff (K:=K) ok _ true).mpr e.ends.2)).mp e

end Wiring.Phase.Guards.Front
