import RN32Proof.Euclidean
open Lean.Grind Std
namespace RN
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K]
variable {d : Nat}
abbrev Chamber := List (Nat × Int)
abbrev coversHypercube := covers_hypercube
def Occupied (bs : List (Array Seg)) (p : Chamber) :=
  ∃ b ∈ bs, ∀ t ∈ p, b[t.1]!.has t.2

-- Local chart of a finite partition: labels are constant inside each chamber.
structure ChartD (p : VecD K d) (axes : List (Nat × Array Int))
    (labelD : VecD K d → Chamber) : Prop where
  nonempty : ∀ t ∈ axes, t.2.toList ≠ []
  localRange : ∃ r : K, 0 < r ∧ ∀ z, BallD p r z → labelD z ∈ orthants axes
  incident : ∀ c ∈ orthants axes, ∀ r : K, 0 < r → ∃ z, BallD p r z ∧ labelD z = c

def ClippedD (lo hi : VecD K d) (f : VecD K d → Chamber) (bs : List (Array Seg))
    (x : VecD K d) := (∀ i, lo i ≤ x i ∧ x i ≤ hi i) ∧ Occupied bs (f x)

theorem OpenInteriorFaceD (lo hi p : VecD K d) (axes : List (Nat × Array Int))
    (f : VecD K d → Chamber) (bs : List (Array Seg)) (chart : ChartD p axes f) :
    InteriorD (ClippedD lo hi f bs) p ↔
    (∀ i, lo i < p i ∧ p i < hi i) ∧ coversHypercube axes bs = true := by
  rw [coversHypercube,star_correct axes bs chart.nonempty]
  constructor
  · rintro ⟨r,hr,h⟩
    constructor
    · intro i
      have a := (h (fun j => p j-r/2) (fun j => by dsimp; grind)).1 i
      have b := (h (fun j => p j+r/2) (fun j => by dsimp; grind)).1 i
      dsimp at a b; grind
    · intro c hc
      obtain ⟨z,v,e⟩ := chart.incident c hc r hr
      rw [← e]; exact (h z v).2
  · rintro ⟨a,b⟩
    obtain ⟨r,hr,u⟩ := chart.localRange
    obtain ⟨s,hs,v⟩ := finite_radius (fun i => p i-lo i) (by intro i; have := a i; grind)
    obtain ⟨t,ht,w⟩ := finite_radius (fun i => hi i-p i) (by intro i; have := a i; grind)
    have small : ∃ e : K, 0 < e ∧ e ≤ r ∧ e ≤ s ∧ e ≤ t := by
      by_cases h : r ≤ s
      · by_cases j : r ≤ t
        · exact ⟨r,by grind⟩
        · exact ⟨t,by grind⟩
      · by_cases j : s ≤ t
        · exact ⟨s,by grind⟩
        · exact ⟨t,by grind⟩
    obtain ⟨e,he,er,es,et⟩ := small
    refine ⟨e,he,fun z hz => ⟨?_,b _ (u z (fun i => by have := hz i; grind))⟩⟩
    intro i
    have c := v i; have g := w i; have := hz i
    grind

theorem ball_interiorD {S : VecD K d → Prop} {p : VecD K d} {r : K}
    (cover : ∀ z, BallD p r z → S z) (y : VecD K d) (hy : BallD p r y) :
    InteriorD S y := by
  obtain ⟨s,hs,v⟩ := finite_radius (fun i => y i-(p i-r)) (by intro i; have := hy i; grind)
  obtain ⟨t,ht,w⟩ := finite_radius (fun i => p i+r-y i) (by intro i; have := hy i; grind)
  have aux (e : K) (a : 0 < e) (b : e ≤ s) (c : e ≤ t) : InteriorD S y := by
    refine ⟨e,a,fun z h => cover z ?_⟩
    intro i
    have u := v i; have g := w i; have := h i
    grind
  by_cases h : s ≤ t
  · exact aux s hs (by grind) h
  · exact aux t ht (by grind) (by grind)

structure TileD (K : Type) (d : Nat) where
  lo : VecD K d
  hi : VecD K d
def TileD.inside (b : TileD K d) (p : VecD K d) := ∀ i, b.lo i < p i ∧ p i < b.hi i
def MarginD (b : TileD K d) (p : VecD K d) (r : K) :=
  ∀ i, b.lo i+r ≤ p i ∧ p i+r ≤ b.hi i
def OrthoD (p q : VecD K d) := ∃ i, ∀ j, j ≠ i → p j = q j
def SegmentD (p q z : VecD K d) := ∀ i,
  (p i ≤ z i ∧ z i ≤ q i) ∨ (q i ≤ z i ∧ z i ≤ p i)
def OnStreamD (p : VecD K d) : List (TileD K d × VecD K d) → VecD K d → Prop
  | [], z => z = p
  | (_,q)::xs, z => SegmentD p q z ∨ OnStreamD q xs z

variable [DecidableEq K] [DecidableLE K]
def checkStreamD (r : K) (tiles : List (TileD K d)) (p : VecD K d) :
    List (TileD K d × VecD K d) → Bool
  | [] => tiles.any fun b => decide (∀ i, b.lo i+r ≤ p i ∧ p i+r ≤ b.hi i)
  | (b,q)::xs =>
    decide (∃ i : Fin d, ∀ j, j ≠ i → p j = q j) &&
    tiles.any (fun a => decide (∀ i, a.lo i = b.lo i ∧ a.hi i = b.hi i)) &&
    decide (∀ i, b.lo i+r ≤ p i ∧ p i+r ≤ b.hi i) &&
    decide (∀ i, b.lo i+r ≤ q i ∧ q i+r ≤ b.hi i) && checkStreamD r tiles q xs

theorem PortalTubeClearanceD (S : VecD K d → Prop) (tiles : List (TileD K d))
    (safe : ∀ b ∈ tiles, ∀ z, b.inside z → S z)
    (r : K) (_hr : 0 < r) (p : VecD K d) (xs : List (TileD K d × VecD K d))
    (ok : checkStreamD r tiles p xs) (z : VecD K d) (hz : OnStreamD p xs z) :
    ∀ y, BallD z r y → S y ∧ InteriorD S y := by
  have inside : ∀ y, BallD z r y → S y := by
    induction xs generalizing p with
    | nil =>
      simp only [checkStreamD,List.any_eq_true,decide_eq_true_eq] at ok
      obtain ⟨b,m,a⟩ := ok
      change z = p at hz
      subst z
      intro y h
      exact safe b m y (fun i => by have := h i; have := a i; grind)
    | cons x xs ih =>
      obtain ⟨b,q⟩ := x
      simp only [checkStreamD,Bool.and_eq_true,List.any_eq_true,decide_eq_true_eq] at ok
      obtain ⟨⟨⟨⟨_,a,m,e⟩,v⟩,w⟩,tail⟩ := ok
      rcases hz with s|s
      · intro y h
        apply safe a m
        intro i
        have := e i; have := v i; have := w i; have := s i; have := h i; grind
      · exact ih q tail s
  exact fun y h => ⟨inside y h,ball_interiorD inside y h⟩
end RN