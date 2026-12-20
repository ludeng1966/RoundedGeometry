import RowsReader
namespace Wiring.Rows
open Pillar
variable {f : Spec} {i j e : Nat} {a b k x y z m n : Int}
open Frame (pow2 pos2 pow2_mono err closest diff)

def farL (f : Spec) := -block f (peak f)-2*ticks f
def xHi (f : Spec) := -block f 2-3*ticks f/2
def west (f : Spec) := -block f (peak f)-(ticks f+2*mult f (peak f))
def east (f : Spec) := -block f 2-7*ticks f/4
def xmax (f : Spec) := -block f 2-ticks f
def lowZ (f : Spec) := -block f 2-5*ticks f/4
def highZ (f : Spec) := -block f 1-3*ticks f/2
def leftGap (f : Spec) := -block f (peak f)-(ticks f+mult f (peak f))
def rightGap (f : Spec) := -block f 3-9*ticks f/8
def core (f : Spec) (s : Bool) :=
  if s then -block f 2-13*ticks f/8 else -block f (peak f)-3*ticks f/2

def zInput (f : Spec) (z : Int) := -block f 2-(9*ticks f/8-z)
def zM (f : Spec) (r : Int) := 7*ticks f/4-2*r-1
def zOut (f : Spec) (r : Int) := -block f 1-zM f r
def Vertical (f : Spec) (z : Int) := -ticks f/16 ≤ z ∧ z ≤ ticks f/16
def Box (f : Spec) (p : Site) :=
  Anch f p.k ∧ farL f ≤ p.x ∧ p.x ≤ xHi f ∧ Vertical f p.z

theorem input_ranks {p : Site} (h : Box f p) :
    (0 < anchorRank f p.k ∧ anchorRank f p.k < (Rank.K (format f):Int)) ∧
    (-(Rank.K (format f):Int) < rank f p.x ∧ rank f p.x < 0) ∧
    (-(Rank.K (format f):Int) < rank f (zInput f p.z) ∧ rank f (zInput f p.z) < 0) := by
  have := tick_size f
  have v := h.2.2.2
  unfold Vertical at v
  have lo := h.2.1; have hi := h.2.2.1
  unfold farL at lo; unfold xHi at hi
  have := rank_bounds f (e:=peak f) (m:=2*ticks f) (by omega) (by omega) (by omega)
  have := rank_bounds f (e:=2) (m:=3*ticks f/2) (by unfold peak; omega) (by omega) (by omega)
  refine ⟨anchor_bounds h.1,by unfold rank at *; omega,?_⟩
  exact rank_bounds f (m:=9*ticks f/8-p.z) (e:=2) (by unfold peak; omega) (by omega) (by omega)

structure Interval where
  lo : Int
  hi : Int
  deriving DecidableEq, Repr

def Interval.Good (f : Spec) (I : Interval) :=
  -(Rank.K (format f):Int) < rank f I.lo ∧ I.lo ≤ I.hi ∧ rank f I.hi < 0

def Interval.Uses (f : Spec) (k x : Int) (I : Interval) := Span f k x I.lo I.hi

/-- The actual two intervals of one word. Horizontal deletions are
compiled out into separate words with predecessor/successor endpoints. -/
structure Word where
  horiz : Interval
  vert : Interval
  deriving DecidableEq, Repr
def Word.Good (f : Spec) (w : Word) :=
  Interval.Good f w.horiz ∧ Interval.Good f w.vert
def Word.Accepts (f : Spec) (p : Site) (w : Word) :=
  Interval.Uses f p.k p.x w.horiz ∧ Interval.Uses f p.k (zInput f p.z) w.vert

def cut (y : Int) (I : Interval) : List Interval :=
  if y < I.lo ∨ I.hi < y then [I] else
    (if I.lo < y then [⟨I.lo,y-1⟩] else []) ++
    (if y < I.hi then [⟨y+1,I.hi⟩] else [])
def splitAtMarks (I : Interval) : List Int → List Interval
  | [] => [I]
  | y::ys => (cut y I).flatMap fun J => splitAtMarks J ys

variable {I J : Interval} {ys : List Int}

theorem cut_good (g : I.Good f) (u : J ∈ cut y I) : J.Good f := by
  simp only [cut] at u
  split at u
  · simp at u; rwa [u]
  simp only [List.mem_append] at u
  rcases u with u|u <;> split at u <;> simp at u <;>
    rw [u] <;> simp only [Interval.Good,rank] at * <;> omega

theorem split_good (g : I.Good f) (u : J ∈ splitAtMarks I ys) : J.Good f := by
  induction ys generalizing I with
  | nil => simp [splitAtMarks] at u; rwa [u]
  | cons y ys ih =>
    rw [splitAtMarks,List.mem_flatMap] at u
    obtain ⟨K,v,w⟩ := u
    exact ih (cut_good g v) w

theorem partition_wall (f : Spec) (y z : Int) :
    (upper f y z ↔ ¬ lower f (y+1) z) ∧ (lower f y z ↔ ¬ upper f (y-1) z) := by
  simp only [upper,lower,Rank.parity,rank,show y+1-block f (f.prec)-1 = y-block f (f.prec) by omega,
    show y-1-block f (f.prec) = y-block f (f.prec)-1 by omega]
  omega

theorem wall_order {a b : Int} (f : Spec) (h : a ≤ b) :
    Rank.wall (format f) 1 a ≤ Rank.wall (format f) 1 b := by
  by_cases e : a=b
  · rw [e]; omega
  have u := Rank.increasing (format f) (d:=1) (by decide) a b (by omega)
  have v := Rank.increasing (format f) (d:=1) (by decide) (a+1) (b+1) (by omega)
  simp only [Rank.center,Rank.wall,Int.ofNat_one,Int.mul_one] at *; omega

theorem lower_weaken (g : lower f b z) (h : a ≤ b) : lower f a z := by
  by_cases e : a=b
  · rwa [e]
  have u := wall_order f (a:=rank f a) (b:=rank f b-1) (by unfold rank; omega)
  have v := Rank.strict (format f) (d:=1) (by decide) (rank f a)
  simp only [lower] at *; omega

theorem upper_weaken (g : upper f a z) (h : a ≤ b) : upper f b z := by
  have w := partition_wall f a z
  have v := partition_wall f b z
  exact v.1.mpr (fun t => w.1.mp g (lower_weaken t (by omega)))

theorem cut_accepts (f : Spec) (k x y : Int) (I : Interval) :
    (∃ J ∈ cut y I, Interval.Uses f k x J) ↔ Interval.Uses f k x I ∧ ¬ Hit f k x y := by
  have w := partition_wall f y (sum f k x)
  have e := partition_wall f (y-1) (sum f k x)
  rw [show y-1+1=y by omega] at e
  simp only [cut,Interval.Uses,Hit,tests]
  split
  · rename_i h
    simp only [List.mem_singleton,exists_eq_left]
    refine ⟨fun m => ⟨m,fun bad => ?_⟩,And.left⟩
    rcases h with h|h
    · exact w.1.mp bad.2 (lower_weaken m.1 (by omega))
    exact e.1.mp (upper_weaken m.2 (by omega)) bad.1
  rename_i h
  have t : upper f (y-1) (sum f k x) → upper f I.hi (sum f k x) := fun m => upper_weaken m (by omega)
  have q : lower f (y+1) (sum f k x) → lower f I.lo (sum f k x) := fun m => lower_weaken m (by omega)
  split <;> split <;> simp only [List.mem_append,List.mem_singleton,List.not_mem_nil,
    false_or,or_false,or_and_right,exists_or,exists_eq_left,false_and,exists_false] <;> grind

theorem split_accepts (f : Spec) (k x : Int) (I : Interval) (ys : List Int) :
    (∃ J ∈ splitAtMarks I ys, Interval.Uses f k x J) ↔
      Interval.Uses f k x I ∧ ¬ ∃ y ∈ ys, Hit f k x y := by
  induction ys generalizing I with
  | nil => simp [splitAtMarks]
  | cons y ys ih =>
    simp only [splitAtMarks,List.mem_flatMap,List.mem_cons]
    constructor
    · rintro ⟨J,⟨K,u,v⟩,h⟩
      obtain ⟨w,n⟩ := (ih K).mp ⟨J,v,h⟩
      obtain ⟨c,b⟩ := (cut_accepts f k x y I).mp ⟨K,u,w⟩
      exact ⟨c,by rintro ⟨q,rfl|m,p⟩; exact b p; exact n ⟨q,m,p⟩⟩
    rintro ⟨c,n⟩
    obtain ⟨K,u,w⟩ := (cut_accepts f k x y I).mpr ⟨c,fun b => n ⟨_,.inl rfl,b⟩⟩
    obtain ⟨J,v,h⟩ := (ih K).mpr ⟨w,by rintro ⟨q,m,p⟩; exact n ⟨_,.inr m,p⟩⟩
    exact ⟨J,⟨K,u,v⟩,h⟩


def Full (f : Spec) (x : Int) := farL f ≤ x ∧ x ≤ xHi f
def Cap (f : Spec) (k : Int) (s : Bool) (x : Int) :=
  Full f x ∧ if s then lower f (east f) (sum f k x) else upper f (west f) (sum f k x)

theorem peak_ok (f : Spec) : 4 ≤ peak f := by have := f.vars; unfold peak; omega
theorem peak_m (f : Spec) : 32 ≤ mult f (peak f) ∧
    16 * mult f (peak f) ≤ ticks f ∧ 8 ∣ mult f (peak f) :=
  mult_bounds f (peak_ok f) (Nat.le_refl _)
theorem peak_T (f : Spec) :
    16 ≤ pow2 (peak f) ∧ pow2 (peak f) * mult f (peak f) = ticks f ∧
    32*pow2 (peak f) ≤ ticks f := by
  have eq := mult_eq f (e:=peak f) (by have := prec_hi f; omega)
  have le := Int.mul_le_mul_of_nonneg_left (peak_m f).1 (Int.le_of_lt (pos2 (peak f)))
  rw [eq,Int.mul_comm] at le
  exact ⟨pow2_mono (i:=4) (peak_ok f),eq,le⟩
theorem core_bounds (f : Spec) :
    farL f < core f false ∧ core f false < leftGap f ∧
    leftGap f + 4 < rightGap f ∧ rightGap f < core f true ∧ core f true < xHi f := by
  have := block_mono f (i:=3) (j:=peak f) (by have := peak_ok f; omega)
  have : block f 3 = block f 2 + ticks f := block_add f 2
  have := peak_m f; have := tick_size f
  simp only [farL,core,leftGap,rightGap,xHi,Bool.false_eq_true,↓reduceIte]; omega

theorem full_span (a : Anch f k) (h : Full f x) : Span f k x (farL f) (xmax f) := by
  have := drift a; have := tick_size f; have := peak_T f
  constructor
  · apply lower_mono _ h.1
    have t := Rank.inc (format f) (rank f (farL f)-1)
    rw [show rank f (farL f)-1+1 = rank f (farL f) by omega] at t
    have q := Int.mul_pos (show 0 < ticks f+k by omega) (unit_pos f)
    simp only [lower,Rank.wall,Int.ofNat_one,Int.mul_one,sum,val,val_anchor a,
      show rank f (farL f)-1+1 = rank f (farL f) by omega]
    omega
  apply upper_mono _ h.2
  have t := Rank.inc (format f) (rank f (xmax f))
  have g : sum f k (xHi f) ≤ val f (xmax f) := by
    rw [xHi,xmax,sum_bin a 2 (by omega) (by omega),val_bin f 2 (by omega) (by omega),
      show pow2 2=4 by rfl]
    exact Int.mul_le_mul_of_nonneg_right (by omega) (Int.le_of_lt (unit_pos f))
  simp only [upper,Rank.wall,Int.ofNat_one,Int.mul_one]
  unfold val at g; omega

theorem core_cap (a : Anch f k) (s : Bool) : Cap f k s (core f s) := by
  have := drift a; have := tick_size f; have := peak_m f
  have c := core_bounds f
  obtain ⟨l,t,u⟩ := peak_T f
  refine ⟨by unfold Full; cases s <;> omega,?_⟩
  cases s
  · simp only [Bool.false_eq_true,↓reduceIte,core,west]
    rw [sum_bin a _ (by omega) (by omega),upper_bin _ _ (by omega) (by omega)]
    have q := Int.mul_le_mul_of_nonneg_left
      (show 4*mult f (peak f) ≤ 3*ticks f/2-ticks f by omega) (Int.le_of_lt (pos2 (peak f)))
    rw [Int.mul_sub,Int.mul_left_comm,t] at q
    rw [Int.add_mul,Int.mul_assoc,Int.mul_comm (mult f (peak f)),t,
      Int.mul_comm (ticks f),Int.mul_comm (3*ticks f/2)]
    omega
  simp only [↓reduceIte,core,east]
  rw [sum_bin a 2 (by omega) (by omega),lower_bin _ 2 (by omega) (by omega),
    show pow2 2=4 by rfl]
  omega

theorem cap_bound (a : Anch f k) {s : Bool} (h : Cap f k s x) :
    if s then rightGap f < x else x < leftGap f := by
  have := drift a; have := tick_size f; have := peak_m f
  obtain ⟨l,t,u⟩ := peak_T f
  cases s
  · simp only [Bool.false_eq_true,↓reduceIte]
    apply Int.lt_of_not_ge
    intro bad
    have w := upper_mono (show upper f (west f) (sum f k x) from h.2) bad
    rw [west,leftGap,sum_bin a _ (by omega) (by omega),upper_bin _ _ (by omega) (by omega),
      Int.add_mul,Int.add_mul,Int.mul_assoc,Int.mul_comm (mult f (peak f)),t] at w
    omega
  simp only [↓reduceIte]
  apply Int.lt_of_not_ge
  intro bad
  have w := lower_mono (show lower f (east f) (sum f k x) from h.2) bad
  rw [east,rightGap,sum_bin a 3 (by omega) (by omega),lower_bin _ 2 (by omega) (by omega),
    show pow2 2=4 by rfl,show pow2 3=8 by rfl] at w
  omega

theorem inside (a : Anch f k) {t : Mark} (h : t.bit < f.r) :
    leftGap f < loc f k t ∧ loc f k t < rightGap f := by
  obtain ⟨l,u⟩ := exp_small h
  have := delete_bounds a l u t.prime
  have := block_mono f (i:=3) (j:=exp t) (by omega)
  have := tick_size f
  unfold leftGap rightGap loc
  by_cases e : exp t = peak f
  · simp only [e] at *
    obtain ⟨lo,m,hi⟩ := peak_T f
    have := peak_m f
    have := drift a
    have b := err_range (div_period l).1 (div_period l).2 k t.prime
    have c : 4*closest k (pow2 (peak f)) t.prime < mult f (peak f) := by
      apply Int.lt_of_not_ge
      intro no
      have hh := Int.mul_le_mul_of_nonneg_right no (Int.le_of_lt (pos2 (peak f)))
      rw [Int.mul_assoc,Int.mul_comm (mult f (peak f)),m] at hh
      unfold err diff at b; split at b <;> omega
    unfold deleteM at *; omega
  have := block_mono f (i:=exp t) (j:=peak f) (by omega)
  have := peak_m f
  omega

end Wiring.Rows
