import RowsCount
import ScaleFrame
open Lean.Grind Std RN Margin
namespace Wiring.Rows
open Pillar
variable {f : Spec} {i j e : Nat} {a b k x y z m n : Int}
variable {c v w l : Nat} {s t : Bool} {r : Int} {p q : Site}

def D (f : Spec) := total (N f) (failures f)
def models (f : Spec) := total (N f) (fun j => (failures f j == 0).toNat)
def insideCount (f : Spec) := total (N f) (trapped f)

theorem wins_pos (f : Spec) : wins f = true ↔ 0 < models f := by
  rw [wins_iff,models,Nat.pos_iff_ne_zero,Ne,total_zero_iff]
  constructor
  · rintro ⟨j,a,h⟩ g
    have := g j a; simp [h] at this
  intro h; apply Classical.byContradiction
  intro no; apply h; intro j a
  simp [show failures f j ≠ 0 from fun g => no ⟨j,a,g⟩]

theorem without (b : f.b = 0) :
    formulaCount f = N f + D f + insideCount f := by
  simp only [formulaCount,buses,b,remaining,show ¬ 1 ≤ (0:Nat) by decide,
    show ¬ 2 ≤ (0:Nat) by decide,false_and,↓reduceIte,List.nil_append,List.length_nil,
    Nat.zero_add,total_add,total_const,Nat.mul_one,D,insideCount]
  omega

theorem single (b : f.b = 1) :
    formulaCount f = 1 + D f + insideCount f := by
  simp [formulaCount,buses,b,remaining,D,insideCount,total_add,Nat.add_assoc]

/-- Use an additive identity so an offset with negative sign is never
silently truncated in Nat. -/
theorem double (b : f.b = 2) :
    formulaCount f + N f + (wins f).toNat = 2 + D f + models f + insideCount f := by
  have localEq (j : Nat) :
      failures f j - 1 + 1 = failures f j + (failures f j == 0).toNat := by
    by_cases h : failures f j = 0
    · simp [h]
    rw [show (failures f j == 0) = false by exact beq_eq_false_iff_ne.mpr h]; simp; omega
  have h := total_ext (n:=N f) (fun i _ => localEq i)
  rw [total_add,total_const,Nat.mul_one,total_add] at h
  have len : (buses f).length + (wins f).toNat = 2 := by
    cases t : wins f <;> simp [buses,t,b]
  simp only [formulaCount,D,models,insideCount,remaining,b,Nat.le_refl,↓reduceIte,total_add]
  omega

theorem serial_count (one : ∀ c, c < f.m → ∀ i, i < f.d → (f.cuts c i).length ≤ 1) :
    (f.b = 0 → formulaCount f = N f + D f) ∧
    (f.b = 1 → formulaCount f = 1 + D f) ∧
    (f.b = 2 → formulaCount f + N f + (wins f).toNat = 2 + D f + models f) := by
  have e : insideCount f = 0 := by
    simp only [insideCount,trapped,total_zero_iff]
    intro j _ c b i d
    have := List.length_filter_le (active (gray j)) (f.cuts c i)
    have := one c b i d
    rw [holes,List.length_map]; omega
  exact ⟨fun b => by rw [without b,e,Nat.add_zero],
    fun b => by rw [single b,e,Nat.add_zero],fun b => by rw [double b,e,Nat.add_zero]⟩

variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
def δ (K : Type) [Field K] (f : Spec) := (1:K) / (2:K)^(2*f.prec+1)
def point (K : Type) [Field K] (f : Spec) (t : Bool) : VecD K 3 :=
  fun i => RealAxis.centre (δ K f) (format f) (coords f (probe f t) i)
def Answer (K : Type) [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K] (f : Spec) (σ : Bool) :=
  Components (region K f (words f) σ)
theorem positive (f : Spec) : (0:K) < δ K f := by
  rw [δ,Field.div_eq_mul_inv,Semiring.one_mul]
  exact Field.IsOrdered.inv_pos_iff.mpr (Frame.power_pos _)

theorem physical_count (complete : CompleteD K) (f : Spec) (σ : Bool) :
    Answer K f σ (formulaCount f) := by
  apply grid_count complete (positive f) (words_good f) (faithful f) σ
  rw [words_exact]; exact rank_count f

theorem answer_iff (complete : CompleteD K) (f : Spec) (σ : Bool) (n : Nat) :
    Answer K f σ n ↔ n = formulaCount f :=
  ⟨fun h => components_unique h (physical_count complete f σ),
   fun e => e.symm ▸ physical_count complete f σ⟩

theorem probe_room (f : Spec) (t : Bool) :
    (cells f (δ K f)).Room (probe f t) (point K f t) 0 := by
  have m := pin_good (anch (N_pos f)) t
  have v := core_bounds f
  have n := N_pos f
  have x : farL f < core f (endSide f t) ∧ core f (endSide f t) < xHi f := by
    cases endSide f t <;> omega
  have a : ∀ i, first f i < coords f (probe f t) i ∧ coords f (probe f t) i < last f i := by
    apply Frame.each <;> simp [first,last,coords,probe,Frame.triple,liveK,rank,anchorRank,zInput] <;> omega
  intro i
  have d := positive (K:=K) f
  have := RealAxis.clipped_center d (format f) (a i).1 (a i).2
  simp only [cells,point]; grind

theorem physical_probe (complete : CompleteD K) (b : f.b=2) (σ : Bool) :
    ArcD (region K f (words f) σ) (point K f false) (point K f true) ↔ 0 < models f := by
  have d := positive (K:=K) f
  have g := regular_grid d f (words f)
  have a (t : Bool) : Allowed f (words f) (probe f t) := by
    rw [words_exact]
    exact .inr (.inr ⟨t,probe_on (by unfold enabled; split <;> omega)⟩)
  have r := probe_room (K:=K) f false
  have s := probe_room (K:=K) f true
  have h := Products.reach_iff complete g (grid_facets d f _) (grid_chains d (faithful f))
    (e:=0) (by grind) (grid_thick d (by grind) f _) (a false) (a true)
    (r.member g (a false) (by grind)) (s.member g (a true) (by grind))
    (r.erode g (a false) σ) (s.erode g (a true) σ)
  change ArcD (Erode (Physical f (δ K f) (words f)) σ 0) _ _ ↔ _
  rw [physical_grid d (words_good f),h.2,words_exact]
  exact (probe_iff (by omega : 2 ≤ f.b)).trans (wins_pos f)

end Wiring.Rows
