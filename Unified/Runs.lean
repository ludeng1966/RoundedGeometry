import Unified.SliceCores

/-! Consecutive ranks cover the entire interval between any two
members, including ties. Move a closed cube across any such run. -/
open Lean.Grind Std
namespace Unified
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
open RN Wiring Wiring.Frame Margin
namespace Rails
variable {f : Formula} {t : Nat} {e : K}
open Pillar
attribute [local instance] Semiring.natCast Ring.intCast
variable {p q : Site} {k l x z : Int} {j : Nat} {v : Port}

theorem span_cell {F : Rank.Format} {δ y : K} {i j : Int} (a : i ≤ j)
    (l : RealAxis.wall δ F (i-1) < y ∨ RealAxis.wall δ F (i-1) = y ∧ Rank.even F i)
    (h : y < RealAxis.wall δ F j ∨ y = RealAxis.wall δ F j ∧ Rank.even F j) :
    ∃ k, i ≤ k ∧ k ≤ j ∧ RealAxis.Cell δ F k y := by
  generalize e : (j-i).toNat = n
  induction n generalizing i with
  | zero =>
    have : j=i := by omega
    subst j
    exact ⟨i,by omega,by omega,l,h⟩
  | succ n ih =>
    by_cases u : y < RealAxis.wall δ F i ∨ y = RealAxis.wall δ F i ∧ Rank.even F i
    · exact ⟨i,by omega,a,l,u⟩
    have step : RealAxis.wall δ F (i+1-1) < y ∨
        RealAxis.wall δ F (i+1-1) = y ∧ Rank.even F (i+1) := by
      rw [show i+1-1=i by omega]
      rw [Rank.parity] at u ⊢
      have : i%2=0 ∨ (i+1)%2=0 := by omega
      grind
    obtain ⟨k,b,c,d⟩ := ih (i:=i+1) (by omega) step (by omega)
    exact ⟨k,by omega,c,d⟩

theorem span_slot {F : Rank.Format} {δ a b y : K} {i j l h : Int} (v : i ≤ j)
    (s : RealAxis.Slot δ F l h i a) (u : RealAxis.Slot δ F l h j b)
    (ay : a ≤ y) (yb : y ≤ b) :
    ∃ k, i ≤ k ∧ k ≤ j ∧ RealAxis.Slot δ F l h k y := by
  have clip : RealAxis.InClip δ F l h y := by
    have := s.1; have := u.1; unfold RealAxis.InClip at *; grind
  obtain ⟨k,g,q,d⟩ := span_cell (δ:=δ) (F:=F) (y:=y) v
    (by have := s.2.1; grind) (by have := u.2.2; grind)
  exact ⟨k,g,q,clip,d⟩

def Route (K : Type) [LE K] [LT K] [Field K] (f : Formula) (t : Nat) (p q : Site) :=
  PolyD (SafeMargin (original f K t) (step K f t)) (core K f t p) (core K f t q)

theorem Route.refl (o : Occupied (geom f) p) (b : Live p.k) : Route K f t p p :=
  .point (core_safe K t o b)

omit [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] in
theorem Route.rev (a : Route K f t p q) : Route K f t q p := PolyD.rev a

omit [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] in
theorem Route.join {r : Site} (a : Route K f t p q) (b : Route K f t q r) :
    Route K f t p r := PolyD.join a b

theorem run (a : Occupied (geom f) p) (b : Occupied (geom f) q)
    (m : Live p.k) (n : Live q.k) (i : Fin 3) (lt : coords f p i < coords f q i)
    (all : ∀ r, coords f p i ≤ r → r ≤ coords f q i →
      ∃ w, Occupied (geom f) w ∧ coords f w i = r ∧
        ∀ j, j ≠ i → coords f w j = coords f p j)
    (same : ∀ j, j ≠ i → coords f q j = coords f p j) : Route K f t p q := by
  let x := core K f t p
  let y := core K f t q
  let e := step K f t
  have pos : 0 < e := step_pos K f t
  have m1 : x i ≤ y i := by
    have l := (core_slot a m (t:=t) (i:=i) (y:=x i) (by change x i-e ≤ _; grind)
      (by change _ ≤ x i+e; grind)).2.2
    have h := (core_slot b n (t:=t) (i:=i) (y:=y i) (by change y i-e ≤ _; grind)
      (by change _ ≤ y i+e; grind)).2.1
    have := RealAxis.monotone (delta_pos K f t) (format f) (i:=coords f p i)
      (j:=coords f q i-1) (by omega)
    grind
  have lp := core_slot a m (t:=t) (i:=i) (y:=x i-e) (by exact le_refl _) (by change _ ≤ x i+e; grind)
  have hp := core_slot b n (t:=t) (i:=i) (y:=y i+e) (by change y i-e ≤ _; grind) (by exact le_refl _)
  refine PolyD.leg ?_
  intro s l u z close
  change ClosedBallD (affineD x y s) e z at close
  have w := between_line x y l u
  obtain ⟨r,g,h,fills⟩ := span_slot (a:=x i-e) (b:=y i+e) (y:=z i)
    (show coords f p i ≤ coords f q i by omega) lp hp
    (by have := close i; have := w i; grind) (by have := close i; have := w i; grind)
  obtain ⟨o,occ,eq,fixed⟩ := all _ g h
  refine ⟨o,occ,fun j => ?_⟩
  by_cases v : j=i
  · subst j
    simp only [cells,eq]; exact fills
  have xy : y j = x j := by simp only [x,y,core,same j v]
  have mid : affineD x y s j = x j := by have := w j; grind
  have rj := close j
  rw [mid] at rj
  simp only [cells,fixed j v]
  exact core_slot a m rj.1 rj.2

end Rails
end Unified
