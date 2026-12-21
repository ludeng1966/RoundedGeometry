import GuardCuts

namespace Wiring.Phase.Guards
open Rank
open Frame (pow2 pos2 pow2_mono pow2_mod pow2_add pow2_step)
variable {F : Format} {x y z i j : Int} {A : Axis}

theorem div_nonneg (F : Format) (i : Int) : 0 ≤ ((i.natAbs / B F:Nat):Int) :=
  Int.natCast_nonneg _
def band (F : Format) (i : Int) : Int :=
  if i < 0 then -((i.natAbs / B F:Nat):Int)-1 else ((i.natAbs / B F:Nat):Int)

def level (F : Format) (i : Int) := i.natAbs / B F - 1
def unit (e : Nat) := pow2 (e+1)

theorem band_mono (F : Format) (l : i ≤ j) : band F i ≤ band F j := by
  have := div_nonneg F i; have := div_nonneg F j
  unfold band
  split <;> split
  · have := Nat.div_le_div_right (c:=B F) (show j.natAbs ≤ i.natAbs by omega)
    omega
  · omega
  · omega
  have := Nat.div_le_div_right (c:=B F) (show i.natAbs ≤ j.natAbs by omega)
  omega

theorem same_level (h : band F i = band F j) : level F i = level F j := by
  have := div_nonneg F i; have := div_nonneg F j
  unfold band at h
  unfold level
  split at h <;> split at h <;> omega

theorem positive_linear (F : Format) {a b : Nat} (eq : a / B F = b / B F) :
    (pos F b:Int) - pos F a = ((b:Int)-a) * pow2 (a/B F-1) := by
  have p : 0 < B F := Nat.pow_pos (by decide)
  have m (i : Nat) := linear F (i/B F) (i%B F) (Nat.le_of_lt (Nat.mod_lt i p))
  have u := m a; have v := m b
  rw [Nat.div_add_mod] at u v
  have da := Nat.div_add_mod a (B F)
  have db := Nat.div_add_mod b (B F)
  rw [← eq] at db v
  rw [u,v,show (b:Int)-a = ((b%B F:Nat):Int)-(a%B F:Nat) by omega]
  simp only [Int.natCast_add,Int.natCast_mul,Int.natCast_pow,Int.sub_mul,pow2,show ((2:Nat):Int)=2 from rfl]
  omega

theorem linear_tick (h : band F i = band F j) :
    tick F j - tick F i = (j-i)*unit (level F i) := by
  have div : i.natAbs / B F = j.natAbs / B F := by
    have := div_nonneg F i; have := div_nonneg F j
    unfold band at h
    split at h <;> split at h <;> omega
  have w := positive_linear F div
  rw [tick,tick,fast_eq,fast_eq,val,val,unit,pow2_step,
    Int.mul_left_comm (j-i) 2]
  have := div_nonneg F i; have := div_nonneg F j
  unfold band at h
  unfold level
  split at h <;> split at h <;> try omega
  · rw [ite_eq_left (by omega),ite_eq_left (by omega),
      show j-i = -((j.natAbs:Int)-i.natAbs) by omega,Int.neg_mul]
    omega
  rw [ite_eq_right (by omega),ite_eq_right (by omega),
    show j-i = (j.natAbs:Int)-i.natAbs by omega]
  omega

theorem tick_form (F : Format) (i : Int) :
    ∃ m : Int, m < 2*(B F:Int) ∧ 0 ≤ m ∧ (0 < level F i → (B F:Int) ≤ m) ∧
      (tick F i = m*unit (level F i) ∨ tick F i = -(m*unit (level F i))) := by
  have p : 0 < B F := Nat.pow_pos (by decide)
  refine ⟨(sig F i.natAbs:Int),?_,by omega,?_,?_⟩
  · simp only [sig,Int.natAbs_natCast]
    have := Nat.mod_lt i.natAbs p
    split <;> omega
  · intro h
    have b : B F ≤ i.natAbs := by
      unfold level at h
      by_cases v : i.natAbs < B F
      · rw [Nat.div_eq_of_lt v] at h; omega
      omega
    simp only [sig,Int.natAbs_natCast]; split <;> omega
  rw [tick,unit,pow2_step,Int.mul_left_comm _ 2]
  simp only [fast,level,pow2]
  split <;> omega

/-- The clipped band code separates the sentinels. -/
def shade (F : Format) (A : Axis) (i : Int) : Int :=
  if i < A.a then band F A.a - 1 else if A.b < i then band F A.b + 1 else band F i

theorem shade_bounds (F : Format) (A : Axis) (i : Int) :
    band F A.a - 1 ≤ shade F A i ∧ shade F A i ≤ band F A.b + 1 := by
  have := band_mono F A.valid
  unfold shade
  split <;> try omega
  split <;> try omega
  have := band_mono F (show A.a ≤ i by omega)
  have := band_mono F (show i ≤ A.b by omega)
  omega

theorem shade_mono (F : Format) (A : Axis) (l : i ≤ j) : shade F A i ≤ shade F A j := by
  have a := shade_bounds F A i
  have b := shade_bounds F A j
  have := band_mono F l
  by_cases e : i < A.a
  · rw [shade,ite_eq_left e]; exact b.1
  by_cases f : A.b < j
  · have eq : shade F A j = band F A.b + 1 := by rw [shade,ite_eq_right (by have := A.valid; omega),ite_eq_left f]
    rw [eq]; exact a.2
  simp only [shade,ite_eq_right e,ite_eq_right f,ite_eq_right (show ¬A.b<i by omega),
    ite_eq_right (show ¬j<A.a by omega)]
  omega

theorem shade_eq (e : shade F A i = shade F A j) (a : A.a ≤ i) (b : j ≤ A.b) (l : i ≤ j) :
    band F i = band F j := by
  simpa [shade,show ¬i<A.a by omega,show ¬j<A.a by omega,
    show ¬A.b<i by omega,show ¬A.b<j by omega] using e

def tag (F : Format) (A : Axis) (i : Int) :=
  shade F A (i-3) + shade F A (i-2) + shade F A (i-1) + shade F A i +
  shade F A (i+1) + shade F A (i+2) + shade F A (i+3)

def allowance (F : Format) (A : Axis) := (7*(band F A.b - band F A.a + 2)).toNat

theorem tag_step (F : Format) (A : Axis) (l : i ≤ j) :
    tag F A i ≤ tag F A j ∧
    (tag F A i = tag F A j → ∀ z, -3 ≤ z → z ≤ 3 → shade F A (i+z) = shade F A (j+z)) := by
  have f (x : Int) := shade_mono F A (show i+x ≤ j+x by omega)
  have a := f (-3); have b := f (-2); have c := f (-1)
  have d := shade_mono F A l; have e := f 1; have g := f 2; have k := f 3
  simp only [tag,Int.sub_eq_add_neg]
  refine ⟨by omega,?_⟩
  intro eq z p q
  have cases : z = -3 ∨ z = -2 ∨ z = -1 ∨ z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> try simp only [Int.add_zero]
  all_goals omega

theorem tag_size (F : Format) (A : Axis) (i j : Int) :
    tag F A j - tag F A i ≤ (allowance F A:Int) := by
  have a (k : Int) : 7*(band F A.a-1) ≤ tag F A k ∧ tag F A k ≤ 7*(band F A.b+1) := by
    have := shade_bounds F A (k-3); have := shade_bounds F A (k-2)
    have := shade_bounds F A (k-1); have := shade_bounds F A k
    have := shade_bounds F A (k+1); have := shade_bounds F A (k+2)
    have := shade_bounds F A (k+3)
    unfold tag; omega
  have := a i; have := a j
  unfold allowance; omega

structure Free (F : Format) (A : Axis) (i j : Int) : Prop where
  left : A.a+3 ≤ i
  right : j+3 ≤ A.b
  all : ∀ t, i-3 ≤ t → t ≤ j+3 → band F i = band F t

/-- If a cut moved while its label stayed put, the entire swept
interval plus three ranks at either end is in one unclipped block. -/
theorem collar (l : A.a-1 ≤ i) (u : j ≤ A.b+1) (p : i < j)
    (h : tag F A i = tag F A j) : Free F A i j := by
  have eq := (tag_step F A (Int.le_of_lt p)).2 h
  have step (x y : Int) (a : i-3 ≤ x) (b : x < y) (c : y ≤ j+3) (d : y=x+1) :
      shade F A x = shade F A y := by
    let t := min 3 (x-i)
    have m := eq t (by unfold t; omega) (by unfold t; omega)
    have := shade_mono F A (show i+t ≤ x by unfold t; omega)
    have := shade_mono F A (show y ≤ j+t by unfold t; omega)
    have := shade_mono F A (Int.le_of_lt b)
    omega
  have left : A.a+3 ≤ i := by
    by_cases e : i-3 < A.a
    · have r := step (A.a-1) A.a (by omega) (by omega) (by omega) (by omega)
      have := A.valid
      rw [shade,ite_eq_left (by omega),shade,ite_eq_right (by omega),ite_eq_right (by omega)] at r
      omega
    omega
  have right : j+3 ≤ A.b := by
    by_cases e : A.b < j+3
    · have r := step A.b (A.b+1) (by omega) (by omega) (by omega) (by omega)
      have := A.valid
      rw [shade,ite_eq_right (by omega),ite_eq_right (by omega),shade,
        ite_eq_right (by omega),ite_eq_left (by omega)] at r
      omega
    omega
  have ends : shade F A (i-3) = shade F A (j+3) := by
    have v := eq 3 (by decide) (by decide)
    have := step (i-3) (i-2) (by omega) (by omega) (by omega) (by omega)
    have := step (i-2) (i-1) (by omega) (by omega) (by omega) (by omega)
    have := step (i-1) i (by omega) (by omega) (by omega) (by omega)
    have := step i (i+1) (by omega) (by omega) (by omega) (by omega)
    have := step (i+1) (i+2) (by omega) (by omega) (by omega) (by omega)
    have := step (i+2) (i+3) (by omega) (by omega) (by omega) (by omega)
    omega
  have whole := shade_eq ends (by omega) (by omega) (by omega)
  refine ⟨left,right,?_⟩
  intro t a b
  have := band_mono F a; have := band_mono F b
  have := band_mono F (show i-3 ≤ i by omega)
  have := band_mono F (show i ≤ j+3 by omega)
  omega

end Wiring.Phase.Guards
