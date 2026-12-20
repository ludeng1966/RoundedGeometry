import Vertical
namespace Wiring.Frame
open Pillar
variable {f : Formula} {i j e : Nat} {a b k x y z m n : Int}

structure Interval where
  lo : Int
  hi : Int
  deriving DecidableEq, Repr

def Interval.Good (f : Formula) (I : Interval) :=
  -(Rank.K (format f):Int) < rank f I.lo ∧ I.lo ≤ I.hi ∧ rank f I.hi < 0

def Interval.Uses (f : Formula) (k x : Int) (I : Interval) := Span f k x I.lo I.hi

/-- The actual two intervals of one word. Horizontal deletions are
compiled out into separate words with predecessor/successor endpoints. -/
structure Word where
  horiz : Interval
  vert : Interval
  deriving DecidableEq, Repr
def Word.Good (f : Formula) (w : Word) :=
  Interval.Good f w.horiz ∧ Interval.Good f w.vert
def Word.Accepts (f : Formula) (p : Site) (w : Word) :=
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

theorem partition_wall (f : Formula) (y z : Int) :
    (upper f y z ↔ ¬ lower f (y+1) z) ∧ (lower f y z ↔ ¬ upper f (y-1) z) := by
  simp only [upper,lower,Rank.parity,rank,show y+1-block f (baseExp f)-1 = y-block f (baseExp f) by omega,
    show y-1-block f (baseExp f) = y-block f (baseExp f)-1 by omega]
  omega

theorem wall_order {a b : Int} (f : Formula) (h : a ≤ b) :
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

theorem cut_accepts (f : Formula) (k x y : Int) (I : Interval) :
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

theorem split_accepts (f : Formula) (k x : Int) (I : Interval) (ys : List Int) :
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

end Wiring.Frame
