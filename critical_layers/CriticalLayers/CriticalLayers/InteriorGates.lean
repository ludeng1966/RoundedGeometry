import CriticalLayers.Information

/-! Phase control. Local coordinates, not the absolute input box,
are common across instances. The active-port axis is indexed by the
unoriented edge. Each direction uses both possible singleton guards. -/
open Lean.Grind Std RN Unified
namespace CriticalLayers
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
variable {d : Nat}
open Wiring Margin
namespace Station
variable {P Q J : Type} [DecidableEq P] [DecidableEq Q] [DecidableEq J]
variable {n m d : Nat} {f : P → Q} {G : Net (P ⊕ Q) J} {r : K}
open Quotients

omit [DecidableEq P] in
theorem phase_shared (A : Deck P n) (B : Deck Q m) (p : P) (q : Q) (f g : P → Q) :
    Shared (phaseNet A B p q f) (phaseNet A B p q g) := ⟨rfl,rfl,fun _ _ _ => rfl⟩

theorem phase_words (A : Deck P n) (B : Deck Q m) (p : P) (q : Q) (f g : P → Q) :
    let L := phaseLayout A B
    (makeProgram L (phaseNet A B p q f)).words = (makeProgram L (phaseNet A B p q g)).words ∧
    (makeProgram L (phaseNet A B p q f)).words.length = n+m+4*(n*m) := by
  constructor
  · rfl
  rw [word_count]
  simp only [phaseNet,directed_size,ite_true]
  omega

theorem phase_fields (complete : CompleteD K)
    (A : Deck P n) (B : Deck Q m) (p : P) (q : Q) :
    let L := phaseLayout A B
    ∃ c : VecD K (n+m+n*m+1) → K, ∀ f : P → Q, FieldOf (Region L (phaseNet A B p q f)) c := by
  let L := phaseLayout A B
  let H := phaseNet A B p q (fun _ => q)
  obtain ⟨c,h⟩ := field_exists complete (by omega) (program_bound (makeProgram L H))
  have a : FieldOf (Region L H) (c ∘ absolute L H) :=
    fun x => (physical L H).clearance.mpr (h _)
  exact ⟨_,fun f => (phase_shared A B p q (fun _ => q) f).common_field L a⟩

namespace Internal
variable {V : Type} [DecidableEq V] {L : Layout V J n m} {H : Net V J} {i j : V}
variable {x y : VecD K (n+m+1)}

def Central (L : Layout V J n m) (x : VecD K (n+m+1)) :=
  x 0 = 0 ∧ (∀ i, 0 ≤ x (L.X i) ∧ x (L.X i) ≤ 16) ∧ ∀ j, x (L.Y j) = 0

theorem Central.away (z : Central L x) :
    SafeMargin (InteriorD (InBox L true 0)) 2 x := by
  intro y near
  refine ⟨1/2,by grind,?_⟩
  intro w h
  simp only [InBox,baseLo,baseHi,ite_true]
  refine ⟨by have := z.1; have := near 0; have := h 0; grind,?_,?_⟩
  · intro i
    have := z.2.1 i; have := near (L.X i); have := h (L.X i); grind
  intro j
  have := z.2.2 j; have := near (L.Y j); have := h (L.Y j); grind

theorem pin_central (L : Layout V J n m) (i : V) : Central L (pin K L true i) := by
  refine ⟨rfl,?_,?_⟩
  · intro k; simp only [pin,Layout.at_x]; split <;> grind
  intro j; simp [pin,Layout.at_y,home]

theorem bend_central (L : Layout V J n m) (i j : V) : Central L (bend K L true i j) := by
  refine ⟨rfl,?_,?_⟩
  · intro k; simp only [bend,Layout.at_x]; split <;> grind
  intro e; simp [bend,Layout.at_y,hub]

theorem Central.segment {z : VecD K (n+m+1)} (a : Central L x) (b : Central L y)
    (s : SegmentD x y z) : Central L z := by
  exact ⟨by have := a.1; have := b.1; have := s 0; grind,
    fun i => by have := a.2.1 i; have := b.2.1 i; have := s (L.X i); grind,
    fun j => by have := a.2.2 j; have := b.2.2 j; have := s (L.Y j); grind⟩

theorem edge_inside (mode : H.inside = true) (L : Layout V J n m)
    (a : active H (2:K) i j) :
    PolyD (fun x => SafeMargin (Region L H) 2 x ∧ Central L x)
      (pin K L true i) (pin K L true j) := by
  have half (u v) (e : active H (2:K) u v) :
      PolyD (fun x => SafeMargin (Region L H) 2 x ∧ Central L x)
        (pin K L true u) (bend K L true u v) := by
    have left : LaneAt L H 2 (pin K L true u) u v := by
      have h := node_lane e L
      rw [mode] at h
      exact h
    have right : LaneAt L H 2 (bend K L true u v) u v := by
      have h := bend_lane e L
      rw [mode] at h
      exact h
    apply PolyD.leg
    intro t l k
    have s := segment_affine (pin K L true u) (bend K L true u v) l k
    exact ⟨(erosion_iff (by grind)).mpr ⟨box_segment left.1 right.1 s,u,
        high_segment left.2.1 right.2.1 s,.inr ⟨v,lane_segment left.2.2 right.2.2 s⟩⟩,
      (pin_central L u).segment (bend_central L u v) s⟩
  have right := half j i (active_rev a)
  rw [show bend K L true j i = bend K L true i j by simp [bend,or_comm]] at right
  exact (half i j a).join right.rev

theorem walk_inside (mode : H.inside = true) (L : Layout V J n m)
    (a : Linked H (2:K) i j) :
    PolyD (fun x => SafeMargin (Region L H) 2 x ∧ Central L x)
      (pin K L true i) (pin K L true j) := by
  induction a with
  | @point i _ =>
    have s := pin_safe (by grind : (0:K) ≤ 2) (by grind) L H i
    rw [mode] at s
    exact .point ⟨s,pin_central _ _⟩
  | step _ _ e => exact edge_inside mode L e
  | rev _ h => exact h.rev
  | join _ _ h k => exact h.join k

def PhysicalBox {s : Nat} (U : Program s) (x : VecD K s) :=
  InsideBoxD (embedPointD U.lo) (embedPointD U.hi) x

theorem critical_inside (mode : H.inside = true) (L : Layout V J n m)
    (a : Linked H (2:K) i j) :
    let U := makeProgram L H
    ArcD (fun x => SafeMargin U.Region 2 x ∧ SafeMargin (InteriorD (PhysicalBox U)) 2 x)
      (embedPointD (K:=K) (probe L H i)) (embedPointD (probe L H j)) := by
  have boxes : Matches (InBox L true 0) (PhysicalBox (makeProgram L H))
      (absolute (K:=K) L H) (relative L H) := by
    refine ⟨translation L H,?_⟩
    intro x
    rw [← mode]
    exact (clip_iff (L:=L) (G:=H) (x:=x)).symm
  dsimp only
  rw [embed_probe,embed_probe,mode]
  exact (walk_inside mode L a).arc.image (translation L H).continuous
    (fun x v => ⟨(((physical L H).margin 2).map x).mp v.1,
      ((boxes.interior.margin 2).map x).mp v.2.away⟩)

end Internal
end Station
end CriticalLayers
