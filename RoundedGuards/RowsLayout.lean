import RowsPhysical
namespace Wiring.Rows
open Pillar
variable {f : Spec} {i j e : Nat} {a b k x y z m n : Int}
variable {c v w l : Nat} {s t : Bool} {r : Int} {p q : Site}
open Frame (pow2)

def stride (f : Spec) : Int := 2*(f.d:Int)
def base (f : Spec) (c : Nat) := stride f * c
def lane (f : Spec) (c i : Nat) := base f c + 2*i
def side (v : Nat) := decide (v%2 = 1)
def startRow (f : Spec) (v : Nat) := max 0 (base f v - stride f)
def stopRow (f : Spec) (v : Nat) := min (J f) (base f v + stride f - 2)
def Rod (f : Spec) (v : Nat) (r : Int) :=
  v ≤ f.m ∧ startRow f v ≤ r ∧ r ≤ stopRow f v
def endV (f : Spec) (t : Bool) := if t then f.m else 0
def endR (f : Spec) (t : Bool) := if t then J f else 0
def enabled (f : Spec) (t : Bool) := (if t then 2 else 1) ≤ f.b
def endSide (f : Spec) (t : Bool) := side (endV f t)
def foot (f : Spec) (t : Bool) (k z : Int) :=
  if t then 4*J f-1 < 4*z+k-2 else 4*z+k-2 < 1
def pin (f : Spec) (t : Bool) := if t then 15*ticks f/256 else -(15*ticks f/256)

theorem stride_pos (f : Spec) : 2 ≤ stride f := by have := f.lanes; unfold stride; omega
theorem base_succ (f : Spec) (c : Nat) : base f (c+1) = base f c + stride f := by
  simp only [base,Int.natCast_succ,Int.mul_add,Int.mul_one]
theorem base_mono (f : Spec) (e : c ≤ v) : base f c ≤ base f v :=
  Int.mul_le_mul_of_nonneg_left (by omega) (by have := stride_pos f; omega)
theorem base_step (f : Spec) (e : c < v) : base f c + stride f ≤ base f v := by
  rw [← base_succ]; exact base_mono f e
theorem base_zero (f : Spec) : base f 0 = 0 := by simp [base]
theorem base_even (f : Spec) (c : Nat) : base f c % 2 = 0 := by
  unfold base stride; rw [Int.mul_assoc]; omega
theorem base_last (f : Spec) : base f f.m = J f + 2 := by unfold base J stride; omega
theorem base_bounds (f : Spec) (h : c < f.m) :
    0 ≤ base f c ∧ base f c + stride f ≤ J f + 2 := by
  have := base_mono f (Nat.zero_le c)
  have := base_step f h
  rw [base_zero] at *
  rw [base_last] at *
  omega
theorem lane_bounds (a : c < f.m) (b : i < f.d) :
    0 ≤ lane f c i ∧ lane f c i ≤ J f ∧ lane f c i % 2 = 0 ∧
    base f c ≤ lane f c i ∧ lane f c i ≤ base f c + stride f - 2 := by
  have := base_bounds f a; have := base_even f c
  unfold stride at *
  unfold lane; omega

theorem side_ne (c : Nat) : side c ≠ side (c+1) := by
  simp only [side,ne_eq,decide_eq_decide]; omega

theorem endpoint (c : Nat) (s : Bool) : ∃ v, (v = c ∨ v = c+1) ∧ side v = s := by
  have := side_ne c
  by_cases h : side c = s
  · exact ⟨c,.inl rfl,h⟩
  exact ⟨c+1,.inr rfl,by cases s <;> cases h₁ : side c <;> cases h₂ : side (c+1) <;> simp_all⟩

theorem rod_iff : Rod f v r ↔ v ≤ f.m ∧ 0 ≤ r ∧ r ≤ J f ∧
    base f v - stride f ≤ r ∧ r ≤ base f v + stride f - 2 := by
  unfold Rod startRow stopRow; omega

theorem lane_rod (a : c < f.m) (b : i < f.d) (h : v = c ∨ v = c+1) :
    Rod f v (lane f c i) := by
  have := lane_bounds a b; have := stride_pos f
  rw [rod_iff]; rcases h with rfl|rfl
  · omega
  rw [base_succ]; omega

theorem rod_end (f : Spec) (t : Bool) : Rod f (endV f t) (endR f t) := by
  have := stride_pos f; have := top_size f
  cases t <;> simp only [rod_iff,endV,endR,Bool.false_eq_true,↓reduceIte,base_zero,base_last] <;> omega

theorem rod_even (h : Rod f v r) (e : r%2 = 0) :
    ∃ c i, c < f.m ∧ i < f.d ∧ r = lane f c i ∧ (v=c ∨ v=c+1) := by
  rw [rod_iff] at h
  have make (c : Nat) (a : c < f.m) (b : v=c ∨ v=c+1)
      (l : base f c ≤ r) (u : r ≤ base f c+stride f-2) :
      ∃ c i, c < f.m ∧ i < f.d ∧ r = lane f c i ∧ (v=c ∨ v=c+1) := by
    have := base_even f c
    unfold stride at u
    exact ⟨c,((r-base f c)/2).toNat,a,by omega,by unfold lane; omega,b⟩
  by_cases hr : base f v ≤ r
  · have := base_last f
    apply make v _ (.inl rfl) hr h.2.2.2.2
    by_cases hv : v=f.m
    · rw [hv] at hr; omega
    omega
  cases v with
  | zero => rw [base_zero] at hr; omega
  | succ v =>
    rw [base_succ] at h hr
    have := base_even f (v+1)
    rw [base_succ] at this
    exact make v (by omega) (.inr rfl) (by omega) (by omega)

theorem z_limits (a : 0 ≤ r) (b : r ≤ J f) :
    ticks f < zM f r ∧ zM f r < 2*ticks f ∧ (-block f 1-zM f r)%2 = 1 := by
  have := tick_size f; have := top_size f
  have := tick_mod f; have := block_even f 1
  unfold zM; omega

theorem z_safe (a : j < N f) (l : 0 ≤ r) (u : r ≤ J f) : Vertical f (r-j) := by
  have := tick_size f; have := top_size f; unfold Vertical; omega

theorem vertical_row (a : Anch f k) (v : Vertical f z) (l : 0 ≤ r) (u : r ≤ J f) :
    Hit f k (zInput f z) (zOut f r) ↔ ∃ j, j < N f ∧ k = liveK j ∧ z+j = r := by
  have := z_limits l u
  have := tick_size f; have := tick_mod f
  unfold Vertical at v
  rw [Hit,zInput,zOut,tests,sum_bin a _ (by omega) (by omega),
    lower_bin f 1 (by omega) (by omega),upper_bin f 1 (by omega) (by omega),
    show pow2 1=2 by rfl,show pow2 2=4 by rfl]
  unfold zM at *
  unfold Anch at a
  unfold liveK
  constructor
  · intro h; exact ⟨((k-2)/4).toNat,by omega,by omega,by omega⟩
  rintro ⟨j,h,w,e⟩; omega

def zBand (f : Spec) (t : Bool) : Interval :=
  if t then ⟨zOut f (J f),highZ f⟩ else ⟨lowZ f,zOut f 0⟩

theorem vertical_pillar (a : Anch f k) (v : Vertical f z) (t : Bool) :
    Interval.Uses f k (zInput f z) (zBand f t) ↔ foot f t k z := by
  have := top_size f; have := tick_size f; have := tick_mod f
  have := drift a
  have := z_limits (f:=f) (r:=0) (by omega) (by omega)
  have := z_limits (f:=f) (r:=J f) (by omega) (by omega)
  unfold Vertical at v
  cases t <;> simp only [Interval.Uses,tests,zBand,foot,zOut,zInput,lowZ,highZ,
    Bool.false_eq_true,↓reduceIte] <;>
    rw [sum_bin a 2 (by omega) (by omega),
      lower_bin f _ (by omega) (by omega),upper_bin f _ (by omega) (by omega)] <;>
    simp only [show pow2 1=2 by rfl,show pow2 2=4 by rfl,zM] at * <;> omega

theorem pin_good (a : Anch f k) (t : Bool) :
    -ticks f/16 < pin f t ∧ pin f t < ticks f/16 ∧ foot f t k (pin f t) := by
  have := drift a; have := top_size f; have := tick_size f
  cases t <;> simp only [pin,foot,Bool.false_eq_true,↓reduceIte] <;> omega

theorem flank (h : Next (liveK j) k) (v : foot f t k z) :
    if t then J f ≤ z+j else z+j ≤ 0 := by
  unfold Next liveK at h; cases t <;> simp [foot] at v ⊢ <;> omega

end Wiring.Rows
