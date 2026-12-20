import ScaleFrame
open Lean.Grind Std RN Margin
namespace Wiring.Frame
open Pillar
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
variable {f : Formula} {δ e : K} {p q : Site} {x y : VecD K 3}
variable {A : Site → Prop} {ws : List Word} {σ : Bool}

theorem shifted_limit (f : Formula) (t : Nat) :
    Rank.K (shifted f t) = Rank.K (format f) := by
  simp only [Rank.K,(exponent_units f t).2]
  rfl

theorem shifted_pos (f : Formula) (t n : Nat) :
    Rank.pos (shifted f t) n = Rank.pos (format f) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Rank.pos,Rank.pos,ih]; rfl

theorem shifted_val (f : Formula) (t : Nat) (i : Int) :
    Rank.val (shifted f t) i = Rank.val (format f) i := by
  simp only [Rank.val,shifted_pos]

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] in
theorem shifted_center (δ : K) (f : Formula) (t : Nat) (i : Int) :
    RealAxis.centre δ (shifted f t) i = RealAxis.centre δ (format f) i := by
  simp only [RealAxis.centre,shifted_val]

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] in
theorem shifted_wall (δ : K) (f : Formula) (t : Nat) (i : Int) :
    RealAxis.wall δ (shifted f t) i = RealAxis.wall δ (format f) i := by
  simp only [RealAxis.wall,Rank.wall,shifted_val]

omit [LE K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] in
theorem shifted_rounds (δ : K) (f : Formula) (t : Nat) (x : K) (i : Int) :
    Rounds δ (shifted f t) x i ↔ Rounds δ (format f) x i := by
  simp only [Rounds,FiniteRank,RealAxis.Cell,shifted_limit,Rank.parity,shifted_wall]

def ShiftedPhysical (f : Formula) (K : Type) [LE K] [LT K] [Field K] (t : Nat)
    (ws : List Word) (x : VecD K 3) :=
  let F := shifted f t
  let c := RealAxis.centre (delta K f t) F
  let passing := fun (I : Interval) (s : K) =>
    ∃ j, Rounds (delta K f t) F s j ∧ c (rank f I.lo) ≤ c j ∧ c j ≤ c (rank f I.hi)
  (∀ i, c (first f i) ≤ x i ∧ x i ≤ c (last f i)) ∧
  ∃ v : VecD Int 3, (∀ i, Rounds (delta K f t) F (x i) (v i)) ∧
    ∃ w ∈ ws, passing w.horiz (c (v 0)+c (v 1)) ∧ passing w.vert (c (v 0)+c (v 2))

omit [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] in
theorem shift_physical (f : Formula) (t : Nat) (ws : List Word) :
    ShiftedPhysical f K t ws = Physical f (delta K f t) ws := by
  funext x
  simp only [ShiftedPhysical,shifted_center,shifted_rounds]
  rfl

def ShiftedProbe (f : Formula) (K : Type) [Field K] (t : Nat) (p : Site) : VecD K 3 :=
  fun i => RealAxis.centre (delta K f t) (shifted f t) (coords f p i)

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] in
theorem shift_probe (f : Formula) (t : Nat) (p : Site) :
    ShiftedProbe f K t p = probePoint f (delta K f t) p := by
  funext i; simp only [ShiftedProbe,probePoint,shifted_center]

-- Every real center and wall of the original format rescales by 2^t.
omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] in
theorem dilation (f : Formula) (t : Nat) (i : Int) :
    RealAxis.centre (delta K f t) (shifted f t) i =
      (2:K)^t * RealAxis.centre (delta K f 0) (format f) i ∧
    RealAxis.wall (delta K f t) (shifted f t) i =
      (2:K)^t * RealAxis.wall (delta K f 0) (format f) i := by
  rw [shifted_center,shifted_wall,delta_shift]
  simp only [RealAxis.centre,RealAxis.wall,RealAxis.embed]
  grind

end Wiring.Frame
