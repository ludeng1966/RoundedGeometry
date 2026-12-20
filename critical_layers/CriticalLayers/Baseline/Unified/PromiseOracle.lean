import Unified.PromiseIndex

/-! Counter scans for cube inclusion and incident faces. The shared
anchor is tested by the original Program on each sample. Invalid
midpoints and endpoints rejected by the union stay rejected. -/
open Lean.Grind Std RN
namespace Unified
namespace Rails
namespace Endpoint
namespace Upper

open Wiring
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
variable {V : CutsD Rat 3} {a b : VecD Rat 3}

variable {I : Instance} {i j : Nat}

def every (test : Nat → Bool) : Nat → Bool
  | 0 => true
  | n+1 => if test n then every test n else false

def someIndex (test : Nat → Bool) (n : Nat) := !(every (fun i => !test i) n)

theorem every_iff (test : Nat → Bool) (n : Nat) : every test n = true ↔
    ∀ i, i<n → test i=true := by
  induction n with
  | zero => simp [every]
  | succ n ih =>
    rw [every]
    split
    · rw [ih]
      constructor
      · intro h i u
        rcases (show i=n ∨ i<n by omega) with rfl|l
        · assumption
        exact h i l
      exact fun t i g => t i (by omega)
    rename_i bad
    exact iff_of_false (by decide) (fun g => bad (g n (by omega)))

theorem some_iff (test : Nat → Bool) (n : Nat) : someIndex test n = true ↔
    ∃ i, i<n ∧ test i=true := by
  have e := every_iff (fun i => !test i) n
  simp only [Bool.not_eq_true',← Bool.not_eq_true] at e
  rw [someIndex,Bool.not_eq_true',← Bool.not_eq_true,e]
  simp

theorem every_view {α : Type} {v : View α} {l : List α} (g : v.Gives l) (t : α → Bool) :
    every (fun i => t (v.fetch i)) v.size = l.all t := by
  apply Bool.eq_iff_iff.mpr
  rw [every_iff,List.all_eq_true]
  constructor
  · intro h a m
    obtain ⟨i,u,rfl⟩ := (g.2 a).mp m
    exact h i u
  exact fun h _ u => h _ (g.has u)

def safe (g : Program 3) (a : VecD Rat 3) : Bool :=
  let q := cube g a
  every (fun i =>
    let y := q.fetch i
    !decide (∀ k, a k-1 ≤ y k ∧ y k ≤ a k+1) || g.diagram.test y) q.size

def face (g : Program 3) (a b : VecD Rat 3) : Bool :=
  (List.finRange 3).all fun i =>
    let q := slid g i
    every (fun j =>
      let z := q.fetch j
      decide ((b i ≤ z → a i ≤ z) ∧ (z ≤ b i → z ≤ a i))) q.size

def incidence (g : Program 3) (a b : VecD Rat 3) := face g a b || face g b a

theorem safe_eq (g : Program 3) (a : VecD Rat 3) :
    safe g a = checks g.diagram.cuts g.diagram.test a :=
  every_view (cube_spec g a)
    (fun y => !decide (∀ k, a k-1 ≤ y k ∧ y k ≤ a k+1) || g.diagram.test y)

theorem face_eq (g : Program 3) (a b : VecD Rat 3) :
    face g a b = faceTestD (walls g) a b := by
  unfold face faceTestD
  apply congrArg (List.all (List.finRange 3))
  funext i
  exact every_view (slid_spec g i)
    (fun z => decide ((b i ≤ z → a i ≤ z) ∧ (z ≤ b i → z ≤ a i)))

theorem incidence_eq (I : Instance) (a b : VecD Rat 3) :
    incidence I.body a b = edge I a b := by
  rw [incidence,face_eq,face_eq]
  rfl

theorem safe_iff (g : Program 3) (a : VecD Rat 3) :
    safe g a = true ↔ SafeMargin g.Region (1:K) (embedPointD a) := by
  rw [safe_eq,checks_iff (K:=K)]

theorem eligible (h : i < (nodes I).size) :
    safe I.body ((nodes I).fetch i) = true ↔ (nodes I).fetch i ∈ allowed I := by
  rw [safe_eq,allowed,List.mem_filter,and_iff_right ((nodes_spec I).has h)]

end Upper

end Endpoint
end Rails
end Unified
