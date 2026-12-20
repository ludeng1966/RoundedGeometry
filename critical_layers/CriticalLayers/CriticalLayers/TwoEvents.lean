import CriticalLayers.RoofFamily
import CriticalLayers.Observation

/-! Worst-case sharpness for an entire filtration, with or without
self-queries. A single fixed binary32 family witnesses the full bound. -/
open Lean.Grind Std RN Unified
namespace CriticalLayers
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
variable {d : Nat}
open Wiring
namespace Station
open Margin Quotients FiltrationCode
namespace Roof
variable {n : Nat} {r : K}

open Capacity

def visible (r : K) (i j : Fin n) := (i = j → r ≠ 3) ∧ (i ≠ j → r ≠ 5/2)

theorem elsewhere (complete : CompleteD K) (a b : Token n)
    (i j : Fin n) (n0 : 0 ≤ r) (h : visible r i j) :
    ArcD (SafeMargin (make a).Region r) (embedPointD (pins n i)) (embedPointD (pins n j)) ↔
    ArcD (SafeMargin (make b).Region r) (embedPointD (pins n i)) (embedPointD (pins n j)) := by
  rw [matrix complete _ _ _ n0,matrix complete _ _ _ n0]
  unfold visible at h
  unfold truth
  grind

theorem separate (K : Type) [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K]
    [Field K] [OrderedRing K] {a b : Token n}
    (eq : ∀ t : K, 0 ≤ t → ∀ i j, truth a t i j ↔ truth b t i j) : a = b := by
  apply Prod.ext
  · apply Partition.ext
    intro i j
    by_cases e : i=j
    · subst j; exact iff_of_true (a.1.laws.refl i) (b.1.laws.refl i)
    have w := eq (5/2) (by grind) i j
    simp only [truth,ite_eq_right e] at w
    grind
  funext i
  have w := eq 3 (by grind) i i
  simp only [truth,ite_true] at w
  apply Bool.eq_iff_iff.mpr
  grind

theorem messages {q : Nat} (complete : CompleteD K) (m : Token n → Fin q)
    (read : Fin q → K → Fin n → Fin n → Prop)
    (ok : ∀ a (t : K), 0 ≤ t → ∀ i j,
      read (m a) t i j ↔ ArcD (SafeMargin (make a).Region t)
        (embedPointD (pins n i)) (embedPointD (pins n j))) :
    bell n * 2^n ≤ q := by
  apply size_bound (tokens n) m
  intro a b e
  apply separate K
  intro t nt i j
  rw [← matrix complete a i j nt,← matrix complete b i j nt,← ok a t nt,← ok b t nt,e]

theorem injective (complete : CompleteD K) {a b : Token n} (eq : make a = make b) : a=b := by
  apply separate K
  intro t nt i j
  rw [← matrix complete a i j nt,← matrix complete b i j nt,eq]

theorem distinct (complete : CompleteD K) {i j : Fin n} (eq : pins n i = pins n j) : i=j := by
  let a : Token n := (Partition.diagonal n,fun _ => true)
  have h := (matrix complete a i i (by grind : (0:K) ≤ 3)).mpr
    (by simp [truth,a])
  have k := (matrix complete a i j (by grind : (0:K) ≤ 3)).mp (by rwa [← eq])
  unfold truth at k
  grind

open Classical in
theorem simultaneous (complete : CompleteD K) (n : Nat) (hn : 0 < n) :
    let N := size n * 2
    ∃ lo hi, ∃ c : VecD K (N+1+1) → K,
      (∀ a : Token n, Star (make a) ∧ (make a).words.length = N*N ∧
        (make a).lo = lo ∧ (make a).hi = hi ∧ FieldOf (make a).Region c ∧
        (∀ mode : Mode, ∀ r : K, 0 ≤ r →
          Components (mode.track (make a).Region r) (counts N n false mode r)) ∧
        (∀ r : K, 0 ≤ r → ∀ i j, ArcD (SafeMargin (make a).Region r)
          (embedPointD (pins n i)) (embedPointD (pins n j)) ↔ truth a r i j) ∧
        (∀ i j, (make a).diagram.solve (pins n i) (pins n j) =
          if i=j then some (3,a.2 i) else some (5/2,decide (a.1.rel i j)))) ∧
      (∀ a b : Token n, SameTower K (make a) (make b)) ∧
      (∀ a b : Token n, ∀ r : K, 0 ≤ r → ∀ i j, visible r i j →
        (ArcD (SafeMargin (make a).Region r) (embedPointD (pins n i)) (embedPointD (pins n j)) ↔
         ArcD (SafeMargin (make b).Region r) (embedPointD (pins n i)) (embedPointD (pins n j)))) := by
  let base := table (n:=n) (.identity _)
  obtain ⟨c,h⟩ := global_field complete n
  refine ⟨base.lo,base.hi,c,?_,fun a b => tower_fixed (perm a) (perm b),
    fun a b _ t i j => elsewhere complete a b i j t⟩
  intro a
  let σ := perm a
  have shape := star (Clique.layout (positions n)) (network σ) (fun x => (σ.toFun x).2)
  exact ⟨shape.1,shape.2.trans (Clique.size (positions n) (fun x => (σ.toFun x).1.1)),
    rfl,rfl,h σ,fun mode _ nt => number complete ⟨0,hn⟩ σ mode nt,
    fun _ nt i j => matrix complete a i j nt,solve complete a⟩

end Roof
end Station

open Station
namespace FiltrationCode
variable {n q : Nat}

theorem full_exact (complete : CompleteD K) :
    Recovery K n q true ↔ bell n * 2^n ≤ q := by
  refine ⟨?_,full_upper⟩
  rintro ⟨read,ok⟩
  obtain ⟨c,f⟩ := Roof.global_field complete n
  let p := fun i => embedPointD (K:=K) (Roof.pins n i)
  have get (a : Token n) := ok _ p c (Roof.make a).Region (f (Roof.perm a))
  let m := fun a => Classical.choose (get a)
  apply size_bound (tokens n) m
  intro a b e
  apply Roof.separate K
  intro t nt i j
  have w (z : Token n) : read _ p c (m z) ⟨t,nt⟩ i j ↔ Roof.truth z t i j :=
    (Classical.choose_spec (get z) ⟨t,nt⟩ i j (.inl rfl)).trans (Roof.matrix complete z i j nt)
  rw [← w a,← w b,e]

theorem exact_costs (complete : CompleteD K) (hn : 2 ≤ n) (bits : Nat) :
    (Recovery K n (2^bits) false ↔ bell n ≤ 2^bits) ∧
    (Recovery K n (2^bits) true ↔ bell n * 2^n ≤ 2^bits) :=
  ⟨off_exact complete hn,full_exact complete⟩

end FiltrationCode
end CriticalLayers
