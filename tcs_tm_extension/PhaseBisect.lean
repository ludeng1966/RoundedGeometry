import PhaseLabels
import PhaseEvaluation

/-! Record every queried rank of an outer bisection, including the
reference label. The inner charge is the number of threshold tests
actually made by the rank finder. -/
namespace Wiring.Phase.Guards
variable {a b n k : Nat} {g : Input}

def probes (p : Nat → Bool) : Nat → Nat → Nat → List Nat
  | 0,_,_ => []
  | k+1,l,u =>
    if l<u then
      let m := (l+u)/2
      m :: if p m then probes p k (m+1) u else probes p k l m
    else []

theorem probes_ok (p : Nat → Bool) (k l u : Nat) :
    (probes p k l u).length = (bisect p k l u).2 ∧
    (probes p k l u).length ≤ k ∧
    ∀ t ∈ probes p k l u, l ≤ t ∧ t < u := by
  induction k generalizing l u with
  | zero => simp [probes,bisect]
  | succ k ih =>
    have a := ih ((l+u)/2+1) u
    have b := ih l ((l+u)/2)
    rw [probes,bisect]
    by_cases e : l<u
    · cases t : p ((l+u)/2) <;>
        simp only [e,t,↓reduceIte,Bool.false_eq_true,List.length_cons,List.mem_cons]
      · refine ⟨by omega,by omega,?_⟩
        rintro x (rfl|m)
        · omega
        have := b.2.2 x m; omega
      refine ⟨by omega,by omega,?_⟩
      rintro x (rfl|m)
      · omega
      have := a.2.2 x m; omega
    simp [e]

namespace Input
def inspectAt (label : Nat → Nat) (a n : Nat) :=
  let p (t : Nat) := decide (label (a+t+1) = label a)
  a :: (probes p (steps n) 0 n).map fun t => a+t+1

theorem inspectAt_ok (label : Nat → Nat) (a n : Nat) :
    (inspectAt label a n).length = (seekBy label a n).2+1 ∧
    (inspectAt label a n).length ≤ steps n+1 ∧
    ∀ i ∈ inspectAt label a n, a ≤ i ∧ i ≤ a+n := by
  let p (t : Nat) := decide (label (a+t+1) = label a)
  have h := probes_ok p (steps n) 0 n
  unfold inspectAt seekBy
  dsimp only
  rw [List.length_cons,List.length_map]
  refine ⟨congrArg Nat.succ h.1,Nat.succ_le_succ h.2.1,?_⟩
  intro i m
  rcases List.mem_cons.mp m with rfl|m
  · omega
  obtain ⟨t,b,rfl⟩ := List.mem_map.mp m
  have := h.2.2 t b; omega

def visits (label : Nat → Nat) : Nat → Nat → Nat → List Nat
  | 0,_,_ => []
  | fuel+1,a,n =>
    let m := (seekBy label a n).1
    inspectAt label a n ++
      if m<n then visits label fuel (a+m+1) (n-m-1)
      else []

theorem visits_ok (label : Nat → Nat) (fuel a n k : Nat) (w : n < 2^(k+1)) :
    (visits label fuel a n).length ≤ (partitionBy label fuel a n).length*(k+2) ∧
    ∀ i ∈ visits label fuel a n, a ≤ i ∧ i ≤ a+n := by
  induction fuel generalizing a n with
  | zero => simp [visits]
  | succ fuel ih =>
    have v := (inspectAt_ok label a n).2
    have z := Front.Cost.steps_bound w
    rw [visits,partitionBy]
    dsimp only
    split
    · rename_i h
      let m := (seekBy label a n).1
      have q := ih (a+m+1) (n-m-1) (by omega)
      simp only [List.length_append,List.length_cons,List.mem_append,
        Nat.succ_mul (partitionBy ..).length]
      unfold m at q
      refine ⟨by omega,?_⟩
      rintro i (l|r)
      · exact v.2 i l
      have := q.2 i r; omega
    simp only [List.append_nil,List.length_cons,List.length_nil]
    exact ⟨by omega,v.2⟩

theorem sum_le {X : Type} {L : List X} {f : X → Nat} {n : Nat} (h : ∀ x ∈ L, f x ≤ n) :
    sum L f ≤ L.length*n := by
  induction L with
  | nil => simp [sum]
  | cons x xs ih =>
    have a := ih (fun y m => h _ (List.mem_cons_of_mem _ m))
    have b := h x (by simp)
    simp only [sum,List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul xs.length] at *
    omega

end Input

namespace Front.Cost
open Unified.Rails.Endpoint
variable {I : Instance} {s : Bits.Stream}

def requests (I : Instance) :=
  let g := extract I
  Input.visits g.score (g.runBound (H I)) 0 (H I)

def partitionTests (I : Instance) :=
  let g := extract I
  Input.sum (requests I) fun j => charges g 0 + charges g j

def thresholdMax (n : Nat) := n*(4*(n+1))
def partitionMax (n : Nat) := runMax n * (n+2) * (2*thresholdMax n)

theorem request_bound (h : readBits3 s = some I) (ok : I.Legal) :
    (requests I).length ≤ ((extract I).runs (H I)).length*(s.length+2) ∧
    ∀ j ∈ requests I, j ≤ H I := by
  have v := Input.visits_ok (extract I).score ((extract I).runBound (H I))
    0 (H I) _ (y_bound h ok).1
  exact ⟨v.1,fun j m => by have := v.2 j m; omega⟩

theorem partition_bound (h : readBits3 s = some I) (ok : I.Legal) :
    partitionTests I ≤ partitionMax s.length := by
  have len := Nat.le_trans (request_bound h ok).1
    (Nat.mul_le_mul_right _ (Nat.le_trans (guard_certificate h ok).2.1 (cap_le h ok)))
  have p : passBound I ≤ thresholdMax s.length := (passes h ok).2
  apply Nat.le_trans _ (Nat.mul_le_mul_right (2*thresholdMax s.length) len)
  apply Input.sum_le; intro j _
  have := charges_le ok 0; have := charges_le ok j; omega

end Front.Cost
end Wiring.Phase.Guards
