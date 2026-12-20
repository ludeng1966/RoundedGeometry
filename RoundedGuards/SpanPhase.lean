import Precision
namespace Wiring.Phase
open Rank
variable {h x y d a b : Int}

/-- A uniform block cut after absorbing the fixed strictness and
half-step offset into the integer threshold. -/
def cut (wall h y : Int) := (wall-y)/h
theorem period (w h y u : Int) (p : 0 < h) :
    cut w h (y+2*u*h) = cut w h y - 2*u ∧
    cut w h (y+2*u*h)%2 = cut w h y%2 := by
  unfold cut
  rw [show w-(y+2*u*h)=w-y-2*u*h by omega,Int.sub_mul_ediv_right _ _ (by omega)]
  omega

theorem stationary (w h y : Int) (p : 0 < h) (l : 2*h ≤ d) :
    cut w h (y+d) + 2 ≤ cut w h y := by
  rw [cut,cut,Int.le_ediv_iff_mul_le p,Int.add_mul]
  have := (Int.le_ediv_iff_mul_le p).mp (Int.le_refl ((w-(y+d))/h))
  omega

theorem even_lattice (a b n : Nat) (l : a ≤ n) (u : b ≤ n) :
    (∃ p : Nat, 2*2^n = (2*p)*2^a) ∧ (∃ q : Nat, 2*2^n = (2*q)*2^b) := by
  obtain ⟨p,h⟩ := Nat.pow_dvd_pow 2 l
  obtain ⟨q,g⟩ := Nat.pow_dvd_pow 2 u
  exact ⟨⟨p,by rw [h,Nat.mul_assoc,Nat.mul_comm p]⟩,⟨q,by rw [g,Nat.mul_assoc,Nat.mul_comm q]⟩⟩

/-- Any encoding at or beyond the first rank of a block is a multiple of
that block's spacing. This also applies to the virtual overflow neighbor. -/
theorem from_block (F : Format) (n : Nat) (i : Int)
    (l : (B F*(n+1):Nat) ≤ i) : (2:Int)^n ∣ val F i := by
  have p : 0 < B F := Nat.pow_pos (by decide)
  have k : n+1 ≤ i.natAbs/B F := by
    rw [Nat.le_div_iff_mul_le p,Nat.mul_comm]; omega
  rw [val,ite_eq_right (by omega),encoding,Int.natCast_mul,Int.natCast_pow]
  exact Int.dvd_mul_of_dvd_right (Frame.pow2_mod (by omega : n ≤ i.natAbs/B F-1))

theorem val_base (F : Format) (n : Nat) :
    val F ((B F*(n+1):Nat):Int) = (B F:Int)*2^n := by
  rw [val,ite_eq_right (by omega),Int.natAbs_natCast,base,Int.natCast_mul,Int.natCast_pow]; rfl

theorem wall_lattice (F : Format) (n : Nat) (i : Int)
    (l : 2*((B F:Int)*2^n) ≤ wall F 1 i ∨ wall F 1 i ≤ -2*((B F:Int)*2^n)) :
    (2:Int)^n ∣ wall F 1 i := by
  let t : Int := (B F*(n+1):Nat)
  have v : val F t = (B F:Int)*2^n := val_base F n
  have neg := odd F t
  have inc := Rank.inc F i
  simp only [wall,Int.ofNat_one,Int.mul_one] at l ⊢
  have mono (x y : Int) (h : x ≤ y) : val F x ≤ val F y := by
    by_cases e : x=y
    · rw [e]; omega
    have z := increasing F (d:=1) (by decide) x y (by omega)
    simp only [Rank.center,Int.ofNat_one,Int.mul_one] at z; omega
  rcases l with h|h
  · have k : t ≤ i := by
      by_cases e : i+1 ≤ t
      · have := mono _ _ e; omega
      omega
    exact Int.dvd_add (from_block F n _ k) (from_block F n _ (by change t ≤ _; omega))
  have k : i+1 ≤ -t := by
    by_cases e : -t ≤ i
    · have := mono _ _ e; omega
    omega
  have aux (j : Int) (h : j ≤ -t) : (2:Int)^n ∣ val F j := by
    have m := from_block F n (-j) (by change t ≤ _; omega)
    rw [odd] at m; simpa using m
  exact Int.dvd_add (aux i (by omega)) (aux _ k)

/-- In units of half a subnormal step, a target spacing of 2^(n+1)
gives a common threshold lattice of step 2^n. -/
theorem grid_threshold (F : Format) (n : Nat) (i z y : Int)
    (target : (2:Int)^n ∣ z)
    (large : 4*((B F:Int)*2^n) ≤ z ∨ z ≤ -4*((B F:Int)*2^n))
    (drift : -2*((B F:Int)*2^n) ≤ y ∧ y ≤ 2*((B F:Int)*2^n))
    (event : wall F 1 i = y+z) : (2:Int)^n ∣ y := by
  have k := wall_lattice F n i (by omega)
  rw [event] at k
  simpa using Int.dvd_sub k target

/-- Grid points are singleton classes. The intervening open intervals
are the other classes, so ties need no uniform strictness assumption. -/
def phase (h y : Int) := 2*(y/h) + if h ∣ y then 0 else 1

theorem same_cell (p : 0 < h) (e : phase h x = phase h y) (t : h ∣ d) :
    (x < d ↔ y < d) ∧ (x = d ↔ y = d) := by
  obtain ⟨k,rfl⟩ := t
  have q : x/h = y/h ∧ (h ∣ x ↔ h ∣ y) := by
    unfold phase at e; split at e <;> split at e <;> omega
  have low : x < h*k ↔ y < h*k := by
    rw [Int.mul_comm,← Int.ediv_lt_iff_lt_mul p,← Int.ediv_lt_iff_lt_mul p,q.1]
  have eq (z : Int) : z=h*k ↔ h ∣ z ∧ z/h=k := by
    constructor
    · rintro rfl; exact ⟨Int.dvd_mul_right _ _,Int.mul_ediv_cancel_left _ (by omega)⟩
    rintro ⟨⟨i,rfl⟩,u⟩
    rw [Int.mul_ediv_cancel_left _ (by omega)] at u
    rw [u]
  exact ⟨low,by rw [eq x,eq y,q.1,q.2]⟩

theorem phase_mono (p : 0 < h) (l : x ≤ y) : phase h x ≤ phase h y := by
  have q : x/h ≤ y/h := (Int.le_ediv_iff_mul_le p).mpr
    (Int.le_trans ((Int.le_ediv_iff_mul_le p).mp (Int.le_refl _)) l)
  unfold phase
  split <;> split <;> try omega
  rename_i t u
  have hy : y/h*h = y := Int.ediv_mul_cancel u
  have ne : x/h ≠ y/h := by
    intro e
    rw [← e] at hy
    have := (Int.le_ediv_iff_mul_le p).mp (Int.le_refl (x/h))
    exact t ⟨x/h,by rw [Int.mul_comm]; omega⟩
  omega

/-- The same 35 labels suffice for all guards at one active spacing.
The bound is independent of the number of listed rectangles. -/
theorem short_span (p : 0 < h) (small : b-a < 16*h) :
    ∃ label : Int → Fin 35,
      (∀ x y, a ≤ x → x ≤ y → y ≤ b → (label x).val ≤ (label y).val) ∧
      ∀ x y, a ≤ x → x ≤ b → a ≤ y → y ≤ b → label x = label y →
        ∀ d, h ∣ d → (x < d ↔ y < d) ∧ (x = d ↔ y = d) := by
  have cap (x : Int) (l : a ≤ x) (u : x ≤ b) :
      0 ≤ phase h x - phase h a ∧ phase h x - phase h a < 35 := by
    have lo := phase_mono p l
    have d := (Int.ediv_lt_iff_lt_mul p).mp (show a/h < a/h+1 by omega)
    have e := (Int.le_ediv_iff_mul_le p).mp (Int.le_refl (x/h))
    rw [Int.add_mul,Int.one_mul] at d
    have t : x/h < a/h+17 := by
      rw [Int.ediv_lt_iff_lt_mul p,Int.add_mul]; omega
    refine ⟨by omega,?_⟩
    unfold phase; split <;> split <;> omega
  let lab := fun x : Int => (⟨(phase h x-phase h a).toNat%35,Nat.mod_lt _ (by decide)⟩ : Fin 35)
  have eq (x) (l : a ≤ x) (u : x ≤ b) : ((lab x).val:Int) = phase h x-phase h a := by
    have := cap x l u
    simp only [lab,Nat.mod_eq_of_lt (by omega : (phase h x-phase h a).toNat < 35)]
    omega
  refine ⟨lab,?_,?_⟩
  · intro x y l m u
    have := eq x l (by omega); have := eq y (by omega) u; have := phase_mono p m
    omega
  intro x y l r t u e d hd
  have g := eq x l r; rw [e,eq y t u] at g
  exact same_cell p (by omega : phase h x = phase h y) hd

theorem nodes (v : Nat → Nat) (baseCost : Nat) (init : v 0 ≤ baseCost)
    (recurrence : ∀ n, v (n+1) ≤ 70*v n + baseCost) (D : Nat) :
    v D ≤ 2*baseCost*70^D := by
  suffices h : v D + baseCost ≤ 2*baseCost*70^D by omega
  induction D with
  | zero => simp; omega
  | succ D ih =>
    rw [Nat.pow_succ,← Nat.mul_assoc]
    have := recurrence D
    omega

end Wiring.Phase
