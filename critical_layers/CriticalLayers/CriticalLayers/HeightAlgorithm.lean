import CriticalLayers.HeightCost

/-! An executable calculation that never lists all Bell partitions.
The first row is initialized by the proved Bell algorithm. Further
rows make children optional by adding the preceding column. -/
open Lean.Grind Std RN
namespace CriticalLayers.Profile
open Station FiltrationCode
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
variable {n : Nat} {H : Matrix K n} {B : Bits n} {i j k : Fin n} {r : K} {full : Bool}
variable [DecidableLE K] [DecidableLT K] [DecidableEq K]
variable {z : K × Fin n}


def accumulate : Nat → Nat → Array Nat
  | 0, width => Array.ofFn (fun i : Fin width => Numbering.ways i.val 0)
  | d+1, width =>
    let xs := accumulate d width
    Array.ofFn (fun i : Fin width => (xs[i.val]?).getD 0 + (xs[i.val-1]?).getD 0)

theorem accumulate_eq (d w k : Nat) (h : k < w) :
    ((accumulate d w)[k]?).getD 0 = factor k d := by
  have get {f : Fin w → Nat} {u : Nat} (l : u < w) : ((Array.ofFn f)[u]?).getD 0 = f ⟨u,l⟩ := by
    have eq : u < (Array.ofFn f).size := by rwa [Array.size_ofFn]
    rw [Array.getElem?_eq_getElem eq,Array.getElem_ofFn]
    rfl
  induction d generalizing k with
  | zero =>
    rw [accumulate,get h,factor]
    exact Numbering.bell_algorithm _
  | succ d ih =>
    rw [accumulate,factor]
    dsimp only
    rw [get h]
    dsimp only
    rw [ih k h,ih (k-1) (by omega)]

def factorDP (k d : Nat) := ((accumulate d (k+1))[k]?).getD 0

theorem factorDP_eq (k d : Nat) : factorDP k d = factor k d :=
  accumulate_eq d (k+1) k (by omega)

def childCount (H : Matrix K n) (full : Bool) (z : K × Fin n) :=
  factorDP (children H z).length (optional H full z).length

def messages (H : Matrix K n) (full : Bool) :=
  ((events H).map (childCount H full)).prod

omit [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K] in
theorem messages_eq (H : Matrix K n) (full : Bool) :
    messages H full = cost H full := by
  have w : childCount H full = localCount H full := by
    funext z; exact factorDP_eq _ _
  rw [messages,cost,w]

theorem sharp_width (g : Good H) (full : Bool) (bits : Nat) :
    CanRecover H full (2^bits) ↔ Solver.width (messages H full) ≤ bits := by
  rw [recover_iff g,Solver.width_iff,messages_eq]

def checkHeight (H : Solver.Heights n) : Bool :=
  check (fun i j => some (H i j,true))

theorem checked_height (H : Solver.Heights n) : checkHeight H = true ↔ Good H := by
  unfold checkHeight
  rw [check_iff]
  constructor
  · rintro ⟨h,t⟩
    have low : ∀ i j, 0 ≤ H i j := fun i j => (h i j).1
    exact (Good.exists_bits low).mp ⟨fun _ _ => true,(tests_iff low).mp t⟩
  intro g
  constructor
  · intro i j
    exact ⟨g.nonneg i j,by simp [Solver.restore,Solver.hit,Solver.value]⟩
  change Tests H (fun _ _ => true)
  refine ⟨fun i j => .inr ⟨g.symm i j,id⟩,?_⟩
  intro i j k
  have := g.triangle i j k
  unfold below; grind

def embed (K : Type) [Field K] (H : Solver.Heights n) : Matrix K n :=
  fun i j => ratLineD (H i j)

variable {R : Solver.Heights n}

omit [DecidableLE K] [DecidableLT K] [DecidableEq K] in
theorem embed_good (g : Good R) : Good (embed K R) := by
  refine ⟨fun i j => (rat_nonneg _).mpr (g.nonneg _ _),?_,?_⟩
  · intro i j; exact (rat_equal _ _).mpr (g.symm i j)
  intro i j k
  simp only [embed,rationalLineD.order]
  exact g.triangle i j k

omit [DecidableLE K] [DecidableLT K] [DecidableEq K] in
theorem embed_bits (g : Good R) (B : Bits n) :
    Coherent (embed K R) B ↔ Coherent R B := by
  rw [← tests_iff (embed_good g).nonneg,← tests_iff g.nonneg]
  simp only [Tests,embed,rat_below]

theorem embed_cost (g : Good R) (full : Bool) :
    cost (embed K R) full = messages R full := by
  have w (q) : cost (embed K R) full ≤ q ↔ cost R full ≤ q := by
    rw [← recover_iff (embed_good g),← recover_iff g]
    simp only [CanRecover,embed_bits g]
  rw [messages_eq]
  exact Nat.le_antisymm ((w _).mpr (Nat.le_refl _)) ((w _).mp (Nat.le_refl _))

end CriticalLayers.Profile
