import CriticalLayers.GraphRetraction

/-! Exact incidences of the geometric realization. Distinct
half-edges can meet only at a common node or their shared bend. -/
open Lean.Grind Std RN Unified
namespace CriticalLayers
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
variable {d : Nat}
open Wiring
namespace Station
variable {V J : Type} {n m : Nat} [DecidableEq V] [DecidableEq J]
variable {L : Layout V J n m} {G : Net V J} {i j k : V} {e : J}
variable {x y z : VecD K (n+m+1)} {r t u : K}
namespace Graph


def leg (L : Layout V J n m) (b : Bool) (i j : V) (t : K) :=
  affineD (node K L b i) (bend K L b i j) t

variable {b : Bool}

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] in
theorem coord (L : Layout V J n m) (b : Bool) (i j k : V) (t : K) :
    leg L b i j t (L.X k) = if k=i then 16 else if k=j then 16*t else 0 := by
  simp only [leg,affineD,node,bend,Layout.at_x]
  grind

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] [DecidableEq J] in
theorem leg_zero (L : Layout V J n m) (b : Bool) (i j : V) :
    leg L b i j (0:K) = node K L b i := by
  funext k; simp only [leg,affineD]; grind

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] [DecidableEq J] in
theorem leg_one (L : Layout V J n m) (b : Bool) (i j : V) :
    leg L b i j (1:K) = bend K L b i j := by
  funext k; simp only [leg,affineD]; grind

theorem node_inj (eq : node K L b i = node K L b j) : i=j := by
  have := congrFun eq (L.X i)
  simp only [node,Layout.at_x,ite_true] at this
  grind

theorem leg_node_iff (ne : i ≠ j) :
    leg L b i j t = node K L b k ↔ i=k ∧ t=0 := by
  constructor
  · intro eq
    have a := congrFun eq (L.X i)
    have d := congrFun eq (L.X j)
    simp only [coord,node,Layout.at_x] at a d
    grind
  rintro ⟨rfl,rfl⟩
  exact leg_zero ..

theorem incidence {l : V} (ij : i ≠ j) (kl : k ≠ l) :
    leg L b i j t = leg L b k l u ↔
      (i=k ∧ (t=0 ∧ u=0 ∨ j=l ∧ t=u)) ∨ (i=l ∧ j=k ∧ t=1 ∧ u=1) := by
  constructor
  · intro eq
    have v (x) := congrFun eq (L.X x)
    simp only [coord] at v
    have a := v i
    have c := v j
    have d := v k
    have e := v l
    by_cases h : i=k
    · subst k; grind
    grind
  rintro (⟨rfl,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩|⟨rfl,rfl,rfl,rfl⟩)
  · rw [leg_zero,leg_zero]
  · rfl
  rw [leg_one,leg_one]
  simp [bend,or_comm]

end Graph
end Station
end CriticalLayers
