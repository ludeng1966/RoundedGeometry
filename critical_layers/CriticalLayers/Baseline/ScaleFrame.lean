import PhysicalReduction
open Lean.Grind Std RN Margin
namespace Wiring.Frame
open Pillar
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
variable {f : Formula} {δ e : K} {p q : Site} {x y : VecD K 3}
variable {A : Site → Prop} {ws : List Word} {σ : Bool}

/-- Unit system for the paper format, optionally shifted by t exponents.
A stored integer coordinate represents half a subnormal step. -/
def denomExp (f : Formula) := 2*prec f + 11
def delta (K : Type) [Field K] (f : Formula) (t : Nat) : K := (2:K)^t / (2:K)^denomExp f
def shifted (f : Formula) (t : Nat) : Rank.Format :=
  ⟨(format f).p,(format f).lo+(t:Int),(format f).hi+(t:Int),(format f).prec,
    by have := (format f).valid; omega⟩

theorem exponent_units (f : Formula) (t : Nat) :
    (shifted f t).lo - ((shifted f t).p:Int) = (t:Int)-(denomExp f:Int) ∧
    (shifted f t).hi-(shifted f t).lo = (format f).hi-(format f).lo := by
  simp only [shifted,format,baseExp,denomExp]; omega

theorem format_size (f : Formula) :
    prec f ≤ 35*f.n+16*f.m+174 ∧ denomExp f ≤ 70*f.n+32*f.m+359 := by
  have := Nat.log2_le_self (U f+1).toNat
  unfold denomExp prec extra exponent U shift H at *
  omega

theorem short_ranks (f : Formula) : Rank.K (format f) < 2^(2*prec f+1) := by
  have h := prec_hi f
  have u : 0 < (2:Nat)^(prec f+prec f) := Nat.pow_pos (by decide)
  have small (n : Nat) : n+1 ≤ 2^n := by
    induction n with
    | zero => decide
    | succ n ih => rw [Nat.pow_succ]; omega
  have r := small (prec f)
  have p : (format f).hi - (format f).lo = ((exponent f.n + baseExp f + 3 : Nat):Int) := by
    simp [format]; omega
  have len : ((format f).hi-(format f).lo).toNat+2 ≤ 2^prec f*2 := by
    rw [p,Int.toNat_natCast]; unfold baseExp; omega
  have z := Nat.mul_le_mul_left (2^prec f) len
  rw [← Nat.mul_assoc,← Nat.pow_add] at z
  have b : Rank.B (format f) = 2^prec f := by simp [Rank.B,format]
  rw [Rank.K,b,show 2*prec f+1=prec f+prec f+1 by omega,Nat.pow_succ]
  omega

theorem power_pos (t : Nat) : 0 < (2:K)^t := by
  induction t with
  | zero => rw [Semiring.pow_zero]; grind
  | succ t ih => rw [Semiring.pow_succ]; exact OrderedRing.mul_pos ih (by grind)

theorem delta_pos (K : Type) [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K]
    [Field K] [OrderedRing K] (f : Formula) (t : Nat) : 0 < delta K f t := by
  rw [delta,Field.div_eq_mul_inv]
  exact OrderedRing.mul_pos (power_pos _) (Field.IsOrdered.inv_pos_iff.mpr (power_pos _))

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] in
theorem delta_shift (f : Formula) (t : Nat) :
    delta K f t = (2:K)^t * delta K f 0 := by
  simp only [delta,Semiring.pow_zero,Field.div_eq_mul_inv,Semiring.one_mul]

theorem clear_units (f : Formula) (z : Nat) :
    delta K f (denomExp f + z) = (2:K)^z := by
  have u := power_pos (K:=K) (denomExp f)
  rw [delta,Nat.add_comm,Semiring.pow_add,Field.div_eq_mul_inv,Semiring.mul_assoc,
    Field.mul_inv_cancel (by grind),Semiring.mul_one]

theorem beyond (complete : CompleteD K) (e : K) : ∃ z : Nat, 2*e < (2:K)^z := by
  apply Classical.byContradiction
  intro no
  let T := fun y : K => ∃ n : Nat, y=(2:K)^n
  have b : ∀ y, T y → y ≤ 2*e := by
    rintro _ ⟨n,rfl⟩
    have : ¬ 2*e < (2:K)^n := fun a => no ⟨n,a⟩
    grind
  obtain ⟨c,hi,lo⟩ := complete T ⟨_,0,rfl⟩ ⟨_,b⟩
  have u := hi _ ⟨0,rfl⟩
  have v := lo (c/2) (by
    rintro _ ⟨n,rfl⟩
    have h := hi _ ⟨n+1,rfl⟩
    rw [Semiring.pow_succ] at h; grind)
  rw [Semiring.pow_zero] at u; grind

end Wiring.Frame
