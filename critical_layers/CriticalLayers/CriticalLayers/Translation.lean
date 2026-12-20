import CriticalLayers.Network
import CriticalLayers.RelativeMotion

/-! Translation to the absolute binary32 inputs, without any rounding
of the base point. For a floor network the translation is independent
of the marked edges. -/
open Lean.Grind Std RN Unified
namespace CriticalLayers
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
variable {d : Nat}
open Wiring
namespace Station
variable {V J : Type} {n m : Nat} [DecidableEq V] [DecidableEq J]
variable {L : Layout V J n m} {G : Net V J} {i j k : V} {e : J}
variable {x y z : VecD K (n+m+1)} {r t u : K}
attribute [local instance] Semiring.natCast Ring.intCast

theorem castN67108896 : ratLineD (K:=K) (-67108896) = -67108896 := by
  have h := lift_int (K:=K) (-67108896)
  simp only [Ring.intCast_neg,Rat.intCast_ofNat] at h
  grind

theorem cast50331648 : ratLineD (K:=K) (50331648) = 50331648 := by
  have h := lift_int (K:=K) (50331648)
  simp only [Rat.intCast_ofNat] at h
  grind

theorem cast33554429 : ratLineD (K:=K) (33554429) = 33554429 := by
  have h := lift_int (K:=K) (33554429)
  simp only [Rat.intCast_ofNat] at h
  grind

theorem cast50331668 : ratLineD (K:=K) (50331668) = 50331668 := by
  have h := lift_int (K:=K) (50331668)
  simp only [Rat.intCast_ofNat] at h
  grind

theorem castN3 : ratLineD (K:=K) (-3) = -3 := by
  have h := lift_int (K:=K) (-3)
  simp only [Ring.intCast_neg,Rat.intCast_ofNat] at h
  grind

theorem cast3 : ratLineD (K:=K) (3) = 3 := by
  have h := lift_int (K:=K) (3)
  simp only [Rat.intCast_ofNat] at h
  grind

theorem castN8 : ratLineD (K:=K) (-8) = -8 := by
  have h := lift_int (K:=K) (-8)
  simp only [Ring.intCast_neg,Rat.intCast_ofNat] at h
  grind

theorem cast8 : ratLineD (K:=K) (8) = 8 := by
  have h := lift_int (K:=K) (8)
  simp only [Rat.intCast_ofNat] at h
  grind

theorem cast12 : ratLineD (K:=K) (12) = 12 := by
  have h := lift_int (K:=K) (12)
  simp only [Rat.intCast_ofNat] at h
  grind

theorem cast24 : ratLineD (K:=K) (24) = 24 := by
  have h := lift_int (K:=K) (24)
  simp only [Rat.intCast_ofNat] at h
  grind

theorem cast16 : ratLineD (K:=K) (16) = 16 := by
  have h := lift_int (K:=K) (16)
  simp only [Rat.intCast_ofNat] at h
  grind

theorem cast6 : ratLineD (K:=K) (6) = 6 := by
  have h := lift_int (K:=K) (6)
  simp only [Rat.intCast_ofNat] at h
  grind

theorem cast5 : ratLineD (K:=K) (5) = 5 := by
  have h := lift_int (K:=K) (5)
  simp only [Rat.intCast_ofNat] at h
  grind

theorem cast2 : ratLineD (K:=K) (2) = 2 := by
  have h := lift_int (K:=K) (2)
  simp only [Rat.intCast_ofNat] at h
  grind

theorem cast_rho (b : Bool) : ratLineD (K:=K) (rho Rat b) = rho K b := by
  cases b <;> simp [rho,rat_halfD,cast5,cast2]

def originY (K : Type) [Field K] (b q : Bool) : K :=
  if b then (if q then 50331648 else 50331668) else 33554429

def origin (K : Type) [Field K] (L : Layout V J n m) (G : Net V J) :=
  L.pack (-67108896:K) (fun _ => 50331648) (fun e => originY K G.inside (G.phase e))

def absolute (L : Layout V J n m) (G : Net V J) (x : VecD K (n+m+1)) : VecD K (n+m+1) :=
  fun k => origin K L G k + x k

def relative (L : Layout V J n m) (G : Net V J) (y : VecD K (n+m+1)) : VecD K (n+m+1) :=
  fun k => y k - origin K L G k

def lowerBox (L : Layout V J n m) (b : Bool) :=
  L.pack (-3:Rat) (fun _ => -8) (fun _ => baseLo Rat b)

def upperBox (L : Layout V J n m) (b : Bool) :=
  L.pack (3:Rat) (fun _ => 24) (fun _ => baseHi Rat b)

def probe (L : Layout V J n m) (G : Net V J) (i : V) := absolute L G (pin Rat L G.inside i)

omit [DecidableEq V] [DecidableEq J] [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] in
@[simp] theorem rel_abs (L : Layout V J n m) (G : Net V J) (x : VecD K (n+m+1)) :
    relative L G (absolute L G x) = x := by funext k; unfold relative absolute; grind

omit [DecidableEq V] [DecidableEq J] [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] in
@[simp] theorem abs_rel (L : Layout V J n m) (G : Net V J) (x : VecD K (n+m+1)) :
    absolute L G (relative L G x) = x := by funext k; unfold relative absolute; grind

theorem lift_origin (L : Layout V J n m) (G : Net V J) :
    embedPointD (K:=K) (origin Rat L G) = origin K L G := by
  refine L.ext ?_ ?_ ?_
  · simp [embedPointD,origin,castN67108896]
  · intro i; simp [embedPointD,origin,cast50331648]
  intro e
  cases hi : G.inside <;> cases ph : G.phase e <;>
    simp [embedPointD,origin,originY,hi,ph,cast33554429,cast50331648,cast50331668]

theorem lift_abs (L : Layout V J n m) (G : Net V J) (z : VecD Rat (n+m+1)) :
    embedPointD (K:=K) (absolute L G z) = absolute L G (embedPointD z) := by
  funext k
  have h : ratLineD (K:=K) (origin Rat L G k) = origin K L G k := congrFun (lift_origin L G) k
  simp only [embedPointD,absolute,← rationalLineD.add,h]

theorem lift_pin (L : Layout V J n m) (b : Bool) (i : V) :
    embedPointD (K:=K) (pin Rat L b i) = pin K L b i := by
  refine L.ext ?_ ?_ ?_
  · simp [embedPointD,pin,rationalLineD.zero]
  · intro k; by_cases h : k=i <;> simp [embedPointD,pin,h,cast16,rationalLineD.zero]
  intro e
  cases b <;> simp [embedPointD,pin,home,cast6,rationalLineD.zero]

theorem embed_probe (L : Layout V J n m) (G : Net V J) (i : V) :
    embedPointD (K:=K) (probe L G i) = absolute L G (pin K L G.inside i) := by
  rw [probe,lift_abs,lift_pin]

theorem clip_iff :
    (∀ k, ratLineD (absolute L G (lowerBox L G.inside) k) ≤ absolute L G x k ∧
      absolute L G x k ≤ ratLineD (absolute L G (upperBox L G.inside) k)) ↔
      InBox L G.inside 0 x := by
  have eq (k) : ratLineD (absolute L G (lowerBox L G.inside) k) ≤ absolute L G x k ∧
      absolute L G x k ≤ ratLineD (absolute L G (upperBox L G.inside) k) ↔
      ratLineD (lowerBox L G.inside k) ≤ x k ∧ x k ≤ ratLineD (upperBox L G.inside k) := by
    change embedPointD _ k ≤ _ ∧ _ ≤ embedPointD _ k ↔ _
    rw [lift_abs,lift_abs]
    unfold absolute embedPointD; grind
  simp only [eq]
  have cl : ratLineD (K:=K) (baseLo Rat G.inside) = baseLo K G.inside := by
    cases G.inside <;> simp [baseLo,castN8,rationalLineD.zero]
  have ch : ratLineD (K:=K) (baseHi Rat G.inside) = baseHi K G.inside := by
    cases G.inside <;> simp [baseHi,cast8,cast12]
  constructor
  · intro m
    refine ⟨?_,?_,?_⟩
    · have := m 0; simp only [lowerBox,upperBox,Layout.at_anchor,castN3,cast3] at this; grind
    · intro i
      have := m (L.X i)
      simp only [lowerBox,upperBox,Layout.at_x,castN8,cast24] at this; grind
    intro j
    have := m (L.Y j)
    simp only [lowerBox,upperBox,Layout.at_y,cl,ch] at this; grind
  rintro ⟨a,u,v⟩
  refine L.coords ?_ ?_ ?_
  · simp only [lowerBox,upperBox,Layout.at_anchor,castN3,cast3]; grind
  · intro i; simp only [lowerBox,upperBox,Layout.at_x,castN8,cast24]; have := u i; grind
  intro j; simp only [lowerBox,upperBox,Layout.at_y,cl,ch]; have := v j; grind

end Station
end CriticalLayers
