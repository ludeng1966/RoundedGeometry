import StationRead
namespace Wiring.Frame
open Pillar
variable {f : Formula} {i j e : Nat} {a b k x y z m n : Int}

def periodExp : Test → Nat
  | .variableBit j _ => exponent (j+1)
  | .filterBit j _ => exponent j + 1

def sense : Test → Bool
  | .variableBit _ v | .filterBit _ v => v

def Alpha (T k : Int) := ∃ a : Int, mag (k-a*T) < T/4
def diff (k T : Int) (v : Bool) := k - if v then T/2 else 0
def closest (k T : Int) (v : Bool) := (diff k T v + T/2)/T
def err (k T : Int) (v : Bool) := diff k T v - closest k T v*T

theorem alpha_pass (l : Live k) (t : Test) :
    Pass k t ↔ (Alpha (pow2 (periodExp t)) k ↔ sense t = true) := by
  cases t with
  | variableBit j v =>
    simp only [periodExp,sense,Pass,scale_exp,bits,branchOne,Alpha]
    rw [show scale (j+1)/4 = 2*scale j by rw [scale_step]; omega]
  | filterBit j v =>
    simp only [periodExp,sense,Pass,pow2_step,scale_exp,filter_phase l,Alpha]
    rw [show 2*scale j/4 = scale j/2 by omega]
    grind

theorem div_period (h : 5 ≤ e) : 16 ∣ pow2 e ∧ 32 ≤ pow2 e :=
  ⟨pow2_mod (i:=4) (by omega),pow2_mono (i:=5) h⟩

theorem err_range {T : Int} (d : 16 ∣ T) (h : 32 ≤ T) (k : Int) (v : Bool) :
    -T ≤ 2*err k T v ∧ 2*err k T v < T := by
  have e := Int.ediv_mul_add_emod (diff k T v+T/2) T
  have m := Int.emod_nonneg (diff k T v+T/2) (show T ≠ 0 by omega)
  have n := Int.emod_lt_of_pos (diff k T v+T/2) (show 0 < T by omega)
  unfold err closest; omega

theorem closest_range {T : Int} (d : 16 ∣ T) (h : 32 ≤ T) (u : Anchor f k) (v : Bool) :
    0 ≤ closest k T v ∧ closest k T v ≤ k+1 := by
  have := drift u
  have er := err_range d h k v
  have df : k-T/2 ≤ diff k T v ∧ diff k T v ≤ k := by cases v <;> simp [diff] <;> omega
  unfold err at er
  by_cases neg : closest k T v < 0
  · have p := spaced (d:=T) (by omega) neg
    rw [Int.zero_mul] at p; omega
  by_cases lt : k+1 < closest k T v
  · have p := spaced (d:=T) (by omega) lt
    have m := Int.mul_le_mul_of_nonneg_left (show 1 ≤ T by omega) (show 0 ≤ k+1 by omega)
    rw [Int.mul_one] at m; omega
  omega

theorem no_tie {T : Int} (d : 16 ∣ T) (l : Live k) (v : Bool) :
    4*err k T v ≠ T ∧ 4*err k T v ≠ -T := by
  obtain ⟨b,hb⟩ := d
  have eq : closest k T v * T = 16*(closest k T v*b) := by rw [hb]; grind
  have := l.form
  unfold err
  cases v <;> simp only [diff,Bool.false_eq_true,↓reduceIte] at * <;> omega

theorem two_halves {T : Int} (d : 16 ∣ T) (h : 32 ≤ T) (l : Live k) (v : Bool) :
    (-T < 4*err k T v ∧ 4*err k T v < T) ↔ ¬(Alpha T k ↔ v = true) := by
  have tie := no_tie d l v
  have range := err_range d h k v
  cases v with
  | false =>
    simp only [err,diff,Bool.false_eq_true,↓reduceIte,Int.sub_zero] at range tie ⊢
    simp only [iff_false,Classical.not_not]
    refine ⟨fun g => ⟨closest k T false,by unfold mag; omega⟩,?_⟩
    rintro ⟨a,p⟩
    unfold mag at p
    rcases (show a < closest k T false ∨ a = closest k T false ∨ closest k T false < a by omega) with s|s|s
    · have := spaced (d:=T) (by omega) s; omega
    · rw [s] at p; omega
    have := spaced (d:=T) (by omega) s; omega
  | true =>
    simp only [err,diff,↓reduceIte,iff_true] at range tie ⊢
    constructor
    · rintro ok ⟨a,w⟩
      unfold mag at w
      by_cases s : a ≤ closest k T true
      · have := Int.mul_le_mul_of_nonneg_right s (show 0 ≤ T by omega); omega
      have := spaced (d:=T) (a:=closest k T true) (b:=a) (by omega) (by omega); omega
    intro out
    have g (a : Int) : ¬ mag (k-a*T) < T/4 := fun p => out ⟨a,p⟩
    have lo := g (closest k T true); have hi := g (closest k T true+1)
    rw [Int.add_mul,Int.one_mul] at hi
    unfold mag at lo hi; omega

end Wiring.Frame
