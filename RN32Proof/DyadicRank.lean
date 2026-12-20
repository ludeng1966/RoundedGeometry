import RN32Proof.IEEE
namespace RN.Route.Fast

/-- A common-denominator presentation of ℤ[1/2]. No normalization:
    3/2 and 6/4 denote one element, not one pair. -/
structure Dyadic where
  mant : Int
  places : Nat

namespace Dyadic
def toRat (a : Dyadic) : Rat := a.mant / (2:Rat)^a.places
def align (a : Dyadic) (n : Nat) : Int := a.mant <<< (n-a.places)
def add (a b : Dyadic) : Dyadic :=
  let n := max a.places b.places
  ⟨a.align n + b.align n,n⟩
def sub (a b : Dyadic) : Dyadic :=
  let n := max a.places b.places
  ⟨a.align n - b.align n,n⟩
def mul (a b : Dyadic) : Dyadic := ⟨a.mant * b.mant,a.places+b.places⟩
def midpoint (a b : Dyadic) : Dyadic :=
  let c := add a b
  ⟨c.mant,c.places+1⟩
def lt (a b : Dyadic) : Bool :=
  let n := max a.places b.places
  decide (a.align n < b.align n)

public theorem aligned (a : Dyadic) (n : Nat) (le : a.places ≤ n) :
    (a.align n : Rat) = a.toRat * 2^n := by
  have pos : 0 < (2:Rat)^a.places := Rat.pow_pos (by decide)
  have eq : (2:Rat)^n = 2^a.places * 2^(n-a.places) := by
    rw [← Lean.Grind.Semiring.pow_add,Nat.add_sub_of_le le]
  rw [align,Int.shiftLeft_eq,Rat.intCast_mul,Rat.intCast_pow,Rat.intCast_ofNat,eq,
    toRat,← Rat.mul_assoc,Rat.div_mul_cancel (by grind)]

@[simp] theorem toRat_add (a b : Dyadic) : (a.add b).toRat = a.toRat + b.toRat := by
  let n := max a.places b.places
  have pos : 0 < (2:Rat)^n := Rat.pow_pos (by decide)
  change ((↑(a.align n + b.align n) : Rat) / 2^n) = _
  rw [Rat.intCast_add,aligned a n (Nat.le_max_left ..),aligned b n (Nat.le_max_right ..),
    ← Rat.add_mul,Rat.mul_div_cancel (by grind)]

@[simp] theorem toRat_sub (a b : Dyadic) : (a.sub b).toRat = a.toRat - b.toRat := by
  let n := max a.places b.places
  have pos : 0 < (2:Rat)^n := Rat.pow_pos (by decide)
  change ((↑(a.align n - b.align n) : Rat) / 2^n) = _
  rw [Rat.intCast_sub,aligned a n (Nat.le_max_left ..),aligned b n (Nat.le_max_right ..)]
  grind

@[simp] theorem toRat_mul (a b : Dyadic) : (a.mul b).toRat = a.toRat * b.toRat := by
  simp only [mul,toRat,Rat.intCast_mul,Lean.Grind.Semiring.pow_add,Rat.div_def]
  grind

@[simp] theorem toRat_midpoint (a b : Dyadic) :
    (a.midpoint b).toRat = (a.toRat + b.toRat)/2 := by
  rw [← toRat_add]
  simp only [midpoint,toRat,Rat.pow_succ,Rat.div_def]
  grind

@[simp] theorem lt_iff (a b : Dyadic) : a.lt b ↔ a.toRat < b.toRat := by
  let n := max a.places b.places
  have pos : 0 < (2:Rat)^n := Rat.pow_pos (by decide)
  simp only [lt,decide_eq_true_eq]
  rw [← Rat.intCast_lt_intCast,aligned a n (Nat.le_max_left ..),aligned b n (Nat.le_max_right ..)]
  exact Lean.Grind.Field.IsOrdered.mul_lt_mul_iff_of_pos_right pos

-- Equality of arbitrary representations is decidable without reducing them.
public theorem align_eq_iff (a b : Dyadic) :
    let n := max a.places b.places
    a.align n = b.align n ↔ a.toRat = b.toRat := by
  have ab := lt_iff a b
  have ba := lt_iff b a
  simp only [lt,decide_eq_true_eq,Nat.max_comm b.places a.places] at ab ba
  dsimp only
  grind

def same : Setoid Dyadic where
  r a b := a.toRat = b.toRat
  iseqv := ⟨fun _ => rfl,fun h => Eq.symm h,fun h g => Eq.trans h g⟩

def value : Quotient same → Rat := Quotient.lift toRat (fun _ _ eq => eq)

public theorem value_injective (a b : Quotient same) (eq : value a = value b) : a = b := by
  induction a using Quotient.inductionOn with
  | _ a =>
    induction b using Quotient.inductionOn with
    | _ b => exact Quotient.sound eq

public theorem value_range (x : Rat) :
    (∃ q, value q = x) ↔ ∃ (m : Int) (p : Nat), (m : Rat) / 2^p = x := by
  constructor
  · rintro ⟨q,e⟩
    induction q using Quotient.inductionOn with
    | _ a => exact ⟨a.mant,a.places,e⟩
  · rintro ⟨m,p,e⟩; exact ⟨Quotient.mk same ⟨m,p⟩,e⟩

@[simp] theorem wallValue (i : Int) : toRat ⟨i,1074⟩ = dyadicD i := Rat.div_def _ _
public theorem halfValue (i : Int) : toRat ⟨i,1075⟩ = (dyadicD i : Rat)/2 := by
  rw [← wallValue]
  change (i:Rat) / 2^(1074+1:Nat) = ((i:Rat) / 2^1074)/2
  rw [Rat.pow_succ]; grind
public theorem eighthValue (i : Int) : toRat ⟨i,1078⟩ = (dyadicD i : Rat)/2/8 := by
  rw [← halfValue]
  change (i:Rat) / 2^(1075+3:Nat) = ((i:Rat) / 2^1075)/8
  rw [Lean.Grind.Semiring.pow_add,show (2:Rat)^3 = 8 by decide]; grind
end Dyadic
end RN.Route.Fast
