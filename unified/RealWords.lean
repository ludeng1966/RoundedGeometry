import PhysicalGrid
open Lean.Grind Std RN Margin
namespace Wiring.Frame
open Pillar
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
variable {f : Formula} {δ e : K} {p q : Site} {x y : VecD K 3}
variable {A : Site → Prop} {ws : List Word} {σ : Bool}

def FiniteRank (F : Rank.Format) (i : Int) :=
  -(Rank.K F:Int) ≤ i ∧ i ≤ (Rank.K F:Int)
def Rounds (δ : K) (F : Rank.Format) (x : K) (i : Int) :=
  FiniteRank F i ∧ RealAxis.Cell δ F i x

def BetweenOutputs (f : Formula) (δ : K) (I : Interval) (x : K) :=
  ∃ j, Rounds δ (format f) x j ∧
    RealAxis.centre δ (format f) (rank f I.lo) ≤ RealAxis.centre δ (format f) j ∧
    RealAxis.centre δ (format f) j ≤ RealAxis.centre δ (format f) (rank f I.hi)

def Takes (f : Formula) (δ : K) (w : Word) (v : VecD Int 3) :=
  let c := RealAxis.centre δ (format f)
  BetweenOutputs f δ w.horiz (c (v 0) + c (v 1)) ∧
  BetweenOutputs f δ w.vert (c (v 0) + c (v 2))

/-- Original physical set. Both sums use the same rounded anchor.
The three inputs are arbitrary field elements in the clipped box.
An overflow cannot witness any of the finite comparisons. -/
def Physical (f : Formula) (δ : K) (ws : List Word) (x : VecD K 3) :=
  (∀ i, RealAxis.InClip δ (format f) (first f i) (last f i) (x i)) ∧
  ∃ v : VecD Int 3, (∀ i, Rounds δ (format f) (x i) (v i)) ∧
    ∃ w ∈ ws, Takes f δ w v

theorem center_le (d : 0 < δ) (F : Rank.Format) (i j : Int) :
    RealAxis.centre δ F i ≤ RealAxis.centre δ F j ↔ i ≤ j := by
  have lt (a b : Int) (h : a < b) : RealAxis.centre δ F a < RealAxis.centre δ F b := by
    apply RealAxis.embed_pos d
    have m := Rank.increasing F (d:=1) (by decide) a b h
    simp only [Rank.center,Int.ofNat_one,Int.mul_one] at m; omega
  rcases (show i<j ∨ i=j ∨ j<i by omega) with h|h|h
  · have := lt i j h; grind
  · rw [h]; grind
  have := lt j i h; grind

theorem exact_output (d : 0 < δ) {I : Interval} (g : I.Good f) (k x : Int) :
    BetweenOutputs f δ I (RealAxis.centre δ (format f) (anchorRank f k) +
      RealAxis.centre δ (format f) (rank f x)) ↔ Interval.Uses f k x I := by
  rw [Interval.Uses,finite_guard g.2.1]
  simp only [BetweenOutputs,Rounds,RealAxis.real_sum d,center_le d,sum,val,
    Int.add_comm (Rank.val (format f) (rank f x))]
  constructor
  · rintro ⟨j,⟨_,m⟩,l,u⟩; exact ⟨j,l,u,m⟩
  rintro ⟨j,l,u,m⟩
  have := g.1; have := g.2.2
  exact ⟨j,⟨⟨by omega,by omega⟩,m⟩,l,u⟩

theorem takes_iff (d : 0 < δ) {w : Word} (u : w.Good f) (p : Site) :
    Takes f δ w (coords f p) ↔ Word.Accepts f p w :=
  and_congr (exact_output d u.1 p.k p.x) (exact_output d u.2 p.k (zInput f p.z))

theorem physical_grid (d : 0 < δ) (g : ∀ w ∈ ws, w.Good f) :
    Physical f δ ws = (cells f δ).Region (Allowed f ws) := by
  funext x
  apply propext
  constructor
  · rintro ⟨inside,v,round,w,h,u⟩
    let p := fromCoords f v
    have eq : coords f p = v := to_from _ _
    have mem : (cells f δ).Member p x := by
      intro i
      simp only [cells,eq]; exact ⟨inside i,(round i).2⟩
    have box : Box f p := range_iff.mp (fun i => RealAxis.slot_idx d (mem i))
    rw [← eq] at u
    exact ⟨p,⟨box,w,h,(takes_iff d (g _ h) _).mp u⟩,mem⟩
  rintro ⟨p,⟨box,w,h,u⟩,mem⟩
  refine ⟨fun i => (mem i).1,coords f p,?_,w,h,(takes_iff d (g _ h) _).mpr u⟩
  intro i
  have := all_finite box i
  exact ⟨⟨by omega,by omega⟩,(mem i).2⟩

end Wiring.Frame
