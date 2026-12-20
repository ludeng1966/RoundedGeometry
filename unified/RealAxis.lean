import SharpWidth
import RankReduction

open Lean.Grind Std RN Margin
namespace Wiring.RealAxis
attribute [local instance] Semiring.natCast Ring.intCast
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
variable {δ x y e : K} {F : Rank.Format} {i j k l u : Int}

/-- δ is half a subnormal step in physical units. All input coordinates
are field elements. The integers here specify the exact centers and walls. -/
def embed (δ : K) (n : Int) := (n:K)*δ
def centre (δ : K) (F : Rank.Format) (i : Int) := embed δ (2*Rank.val F i)
def wall (δ : K) (F : Rank.Format) (i : Int) := embed δ (Rank.wall F 1 i)
def Cell (δ : K) (F : Rank.Format) (i : Int) (x : K) :=
  (wall δ F (i-1) < x ∨ wall δ F (i-1) = x ∧ Rank.even F i) ∧
  (x < wall δ F i ∨ x = wall δ F i ∧ Rank.even F i)

def InClip (δ : K) (F : Rank.Format) (l u : Int) (x : K) :=
  centre δ F l ≤ x ∧ x ≤ centre δ F u

def Slot (δ : K) (F : Rank.Format) (l u i : Int) (x : K) :=
  InClip δ F l u x ∧ Cell δ F i x

def lower (δ : K) (F : Rank.Format) (l i : Int) :=
  if i=l then centre δ F i else wall δ F (i-1)
def upper (δ : K) (F : Rank.Format) (u i : Int) :=
  if i=u then centre δ F i else wall δ F i

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] in
theorem embed_add (δ : K) (i j : Int) : embed δ (i+j) = embed δ i + embed δ j := by
  simp only [embed,Ring.intCast_add,Semiring.right_distrib]

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] in
theorem embed_one (δ : K) : embed δ 1 = δ := by unfold embed; grind

theorem embed_pos (d : 0 < δ) (g : i < j) : embed δ i < embed δ j := by
  have v := OrderedRing.pos_intCast_of_pos (R:=K) _ (show 0 < j-i by omega)
  have p := OrderedRing.mul_pos v d
  rw [Ring.intCast_sub,subMulD] at p
  unfold embed; grind

theorem embed_order (d : 0 < δ) (i j : Int) :
    (embed δ i < embed δ j ↔ i < j) ∧ (embed δ i = embed δ j ↔ i=j) := by
  rcases (show i<j ∨ i=j ∨ j<i by omega) with h|h|h
  · have := embed_pos d h; grind
  · rw [h]; grind
  have := embed_pos d h; grind

theorem embed_gap (d : 0 < δ) (g : i < j) : embed δ i + δ ≤ embed δ j := by
  by_cases h : i+1=j
  · rw [← h,embed_add,embed_one]; grind
  have := embed_pos d (i:=i+1) (j:=j) (by omega)
  rw [embed_add,embed_one] at this; grind

theorem gap (d : 0 < δ) (F : Rank.Format) (i : Int) :
    centre δ F i + δ ≤ wall δ F i ∧ wall δ F i + δ ≤ centre δ F (i+1) := by
  have v := Rank.inc F i
  unfold wall centre
  constructor <;> apply embed_gap d <;> simp only [Rank.wall,Int.ofNat_one,Int.mul_one] <;> omega

theorem around (d : 0 < δ) (F : Rank.Format) (i : Int) :
    wall δ F (i-1)+δ ≤ centre δ F i ∧ centre δ F i+δ ≤ wall δ F i :=
  ⟨by simpa using (gap d F (i-1)).2,(gap d F i).1⟩

theorem monotone (d : 0 < δ) (F : Rank.Format) (h : i ≤ j) : wall δ F i ≤ wall δ F j := by
  by_cases n : i=j
  · rw [n]; grind
  have e := Rank.increasing F (d:=1) (by decide) i j (by omega)
  have v := Rank.increasing F (d:=1) (by decide) (i+1) (j+1) (by omega)
  have p : Rank.wall F 1 i < Rank.wall F 1 j := by
    simp only [Rank.wall,Rank.center,Int.ofNat_one,Int.mul_one] at *; omega
  have := embed_pos d p; unfold wall; grind

theorem skips (d : 0 < δ) (F : Rank.Format) (h : i < j) :
    wall δ F i < wall δ F j := by
  have g := gap d F i
  have q := gap d F (i+1)
  have := monotone d F (i:=i+1) (j:=j) (by omega)
  grind

theorem no_pair (d : 0 < δ) (a : Cell δ F i x) (b : Cell δ F j x) (h : i < j) : False := by
  have aw := a.2; have bw := b.1
  by_cases m : i+1=j
  · rw [show j-1=i by omega] at bw
    simp only [Rank.parity] at aw bw
    have : i%2 ≠ 0 ∨ j%2 ≠ 0 := by omega
    grind
  have := skips d F (i:=i) (j:=j-1) (by omega)
  grind

theorem unique (d : 0 < δ) (a : Cell δ F i x) (b : Cell δ F j x) : i=j := by
  rcases (show i<j ∨ i=j ∨ j<i by omega) with h|h|h
  · exact False.elim (no_pair d a b h)
  · exact h
  exact False.elim (no_pair d b a h)

theorem slot_idx (d : 0 < δ) (h : Slot δ F l u i x) : l ≤ i ∧ i ≤ u := by
  unfold Slot InClip Cell at h
  by_cases s : i < l
  · have := monotone d F (i:=i) (j:=l-1) (by omega)
    have := around d F l; grind
  by_cases t : u < i
  · have := monotone d F (i:=u) (j:=i-1) (by omega)
    have := around d F u; grind
  omega

end Wiring.RealAxis
