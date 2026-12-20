import CriticalLayers.AllRadii
import CriticalLayers.FiniteMax

/-! Complete spectra with prescribed heights. Coherence is an intrinsic
condition on the table. No geometric data occur in that condition. -/
open Lean.Grind Std RN Unified
namespace CriticalLayers.Profile
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
variable {d n : Nat}

abbrev Matrix (K : Type) (n : Nat) := Fin n → Fin n → K
abbrev Bits (n : Nat) := Matrix Bool n

def within (h : K) (includeTop : Bool) (r : K) :=
  r < h ∨ r = h ∧ includeTop = true

def link (H : Matrix K n) (B : Bits n) (r : K) (i j : Fin n) :=
  within (H i j) (B i j) r

/-- Symmetry and transitivity are required even for repeated indices.
There is deliberately no global reflexivity assumption. -/
structure Coherent (H : Matrix K n) (B : Bits n) : Prop where
  rev : ∀ ⦃r⦄, 0 ≤ r → ∀ ⦃i j⦄, link H B r i j → link H B r j i
  join : ∀ ⦃r⦄, 0 ≤ r → ∀ ⦃i j k⦄, link H B r i j → link H B r j k → link H B r i k

def Realizes (H : Matrix K n) (B : Bits n) (S : VecD K d → Prop)
    (p : Fin n → VecD K d) :=
  ∀ r, 0 ≤ r → ∀ i j, ArcD (SafeMargin S r) (p i) (p j) ↔ link H B r i j

variable {H : Matrix K n} {B D : Bits n} {i j k : Fin n}
variable {u v r t a b : K} {x y z : VecD K (n+1)}


theorem within.le {m : Bool} (h : within a m r) : r ≤ a := by
  unfold within at h
  grind

theorem within.down {m : Bool} (h : within a m r) (l : t ≤ r) : within a m t := by
  unfold within at *
  grind

theorem link.le (h : link H B r i j) : r ≤ H i j := within.le h

omit [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] in
theorem Coherent.source (ok : Coherent H B) (nr : 0 ≤ r) (h : link H B r i j) :
    link H B r i i := ok.join nr h (ok.rev nr h)

theorem Realizes.necessary {S : VecD K d → Prop} {p : Fin n → VecD K d}
    (w : Realizes H B S p) : Coherent H B := by
  constructor
  · intro t nt i j m
    exact (w t nt j i).mp ((w t nt i j).mpr m).rev
  intro t nt i j k m v
  exact (w t nt i k).mp (((w t nt i j).mpr m).join ((w t nt j k).mpr v))

/-- The common scale does not use any of the endpoint decisions. -/
structure Scale (H : Matrix K n) (a : K) : Prop where
  pos : 0 < a
  low : ∀ i j, 0 ≤ H i j
  high : ∀ i j, H i j < a

theorem scale_exists (nonneg : ∀ i j, 0 ≤ H i j) : ∃ a, Scale H a := by
  let ids := List.finRange n
  let w := fun i => Station.Graph.peak ids (H i)
  obtain ⟨pos,ge⟩ := Station.Graph.peak_ge ids w
  refine ⟨Station.Graph.peak ids w + 1,by grind,nonneg,?_⟩
  intro i j
  have b := ge i (List.mem_finRange _)
  have g : H i j ≤ w i := (Station.Graph.peak_ge ids _).2 j (List.mem_finRange _)
  grind

def lift (u : K) (x : Fin n → K) : VecD K (n+1) :=
  Fin.cases (motive:=fun _ => K) u x

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K] in
@[simp] theorem lift_zero (u : K) (x : Fin n → K) : lift u x 0 = u := rfl

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K] in
@[simp] theorem lift_succ (u : K) (x : Fin n → K) (i : Fin n) : lift u x i.succ = x i := rfl

def pinAt (a : K) (i : Fin n) (u : K) :=
  lift u (fun k => if k=i then 2*a else -(2*a))

def pins (a : K) (i : Fin n) := pinAt a i (2*a)

theorem distinct (pos : 0 < a) (eq : pins a i = pins a j) : i=j := by
  have z := congrFun eq i.succ
  simp only [pins,pinAt,lift_succ,ite_true] at z
  split at z <;> grind

/-- All auxiliary constraints are lower closed or a single upper test
in coordinate zero. Only the upper endpoints can change ownership. -/
def space (H : Matrix K n) (a : K) (B : Bits n) (x : VecD K (n+1)) :=
  (∀ v, -(4*a) ≤ x v ∧ x v ≤ 4*a) ∧
  (∃ i : Fin n, a < x i.succ) ∧
  (∀ i : Fin n, 0 ≤ x i.succ → within (2*a + H i i) (B i i) (x 0)) ∧
  (∀ i j : Fin n, i ≠ j → 0 ≤ x i.succ → 0 ≤ x j.succ →
    -(H i j) ≤ x 0 ∧ within (H i j) (B i j) (x 0))

omit [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] in
theorem bounded (H : Matrix K n) (a : K) (B : Bits n) : BoxBoundD (space H a B) :=
  ⟨fun _ => -(4*a),fun _ => 4*a,fun _ h => h.1⟩

end CriticalLayers.Profile
