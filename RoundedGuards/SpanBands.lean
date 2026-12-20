import RowsGray

/-! Section 3.3. A seam can enter at either of its two slices. Work
with a mask of anchor ranks containing the distinguished rank and no
others except possibly its two neighbors. -/
namespace Wiring.Rows.Template
open Pillar
open Frame (pow2 pos2 pow2_mono pow2_add no_tie err)
variable {f : Spec} {i j n : Nat} {k z x y : Int}

def frame (r : Nat) (a : 0 < r) : Spec :=
  ⟨r,r+8,1,1,0,fun _ _ => [],a,by decide,by decide,by decide,Nat.le_refl _,
    Nat.pow_le_pow_right (n:=2) (i:=8) (by decide) (by omega),by simp,by simp⟩

theorem flank_hit (a : j < N f) (b : i < f.r) (n : Next (liveK j) k)
    (h : gray j i = true) (x : Int) :
    Hit f k x (mark f ⟨i,false⟩) ↔ x = loc f (liveK j) ⟨i,false⟩ := by
  let t : Mark := ⟨i,false⟩
  have a' := anch a
  have u : Anch f k := by unfold Anch liveK Next at *; omega
  obtain ⟨l,r⟩ := exp_small (t:=t) b
  obtain ⟨d,p⟩ := div_period l
  have g := half_step l
  have c := delete_bounds a' l r false
  have w := mark_bounds f l r false
  have v := read_error f (liveK j) l r false
  have activeBit : ¬ (Frame.Alpha (pow2 (exp t)) (liveK j) ↔ false = true) := by
    simp [t,exp,gray_read,h]
  have tag := (two_halves d p (live j) false).mpr activeBit
  have ev : 2 ∣ err (liveK j) (pow2 (exp t)) false := by
    have := Int.dvd_mul_of_dvd_right (Int.dvd_trans (by decide : (2:Int) ∣ 16) d)
      (b:=Frame.closest (liveK j) (pow2 (exp t)) false)
    simp only [err,Frame.diff,Bool.false_eq_true,↓reduceIte,Int.sub_zero]
    exact Int.dvd_sub (by unfold liveK; omega) this
  let e := err (liveK j) (pow2 (exp t)) false + (k-liveK j)
  have m : ticks f + k - deleteM f (liveK j) (exp t) false * pow2 (exp t) +
      markM f (exp t) false * pow2 (exp t-1) = e := by unfold e; omega
  unfold Next at n
  have l' : -pow2 (exp t-1) < 2*e ∧ 2*e < pow2 (exp t-1) := by unfold e; omega
  change Hit f k x (-block f (exp t-1)-markM f (exp t) false) ↔
    x = -block f (exp t)-deleteM f (liveK j) (exp t) false
  rw [singleton u (by omega) (by omega) (by omega) (by omega) m (by omega) (by omega)]
  omega

def V (f : Spec) := ticks f*unit f
def Z (f : Spec) (n : Nat) :=
  block f (n.log2 + f.prec) + (n:Int)*mult f n.log2
def valZ (f : Spec) := Rank.val (format f)
def top (f : Spec) := 10*f.r+6

theorem limit (f : Spec) : top f < 2^(f.r+5) := by
  suffices g : ∀ n : Nat, 10*n+6 < 2^(n+5) from g f.r
  intro n; induction n with
  | zero => decide
  | succ n ih =>
    rw [show n+1+5 = n+5+1 by omega,Nat.pow_succ]
    have : 32 ≤ 2^(n+5) := Nat.pow_le_pow_right (n:=2) (i:=5) (by decide) (by omega)
    omega

theorem z_codes (l : 0 < n) (u : n ≤ top f) :
    valZ f (Z f n) = n*V f ∧ 0 < Z f n ∧ Z f n < (Rank.K (format f):Int) := by
  have hi := limit f
  have h : n.log2 < f.r+5 := by
    have := (Nat.le_log2 (n:=n) (k:=f.r+5) (by omega)); omega
  have b := f.large
  have eq := mult_eq f (e:=n.log2) (by omega)
  have l' : pow2 n.log2 ≤ (n:Int) := by
    have a : ((2^n.log2:Nat):Int) ≤ (n:Int) := by have := Nat.log2_self_le (n:=n) (by omega); omega
    rw [Int.natCast_pow] at a; exact a
  have u' : (n:Int) < 2*pow2 n.log2 := by
    have a : (n:Int) < ((2^(n.log2+1):Nat):Int) := by have := Nat.lt_log2_self (n:=n); omega
    rw [Int.natCast_pow] at a
    rw [← Frame.pow2_step]; exact a
  have g : 0 < mult f n.log2 := pos2 _
  have low := Int.mul_le_mul_of_nonneg_right l' (Int.le_of_lt g)
  have high := Int.mul_lt_mul_of_pos_right u' g
  rw [eq] at low; rw [Int.mul_assoc,eq] at high
  have t := rank_bounds f (e:=n.log2) (m:=n*mult f n.log2)
    (by unfold peak; omega) low (by omega)
  unfold rank at t
  have r : block f (n.log2 + f.prec) = block f n.log2 + block f f.prec := by
    unfold block; rw [Int.natCast_add,Int.add_mul]
  refine ⟨?_,by unfold Z; omega,by unfold Z; omega⟩
  rw [valZ,Z,raw_bin f _ low (by omega),pow2_add,V,← eq,unit]
  grind

theorem up (f : Spec) (h : x < y) : valZ f x < valZ f y := by
  simpa only [Rank.center,Int.ofNat_one,Int.mul_one,valZ] using
    Rank.increasing (format f) (d:=1) (by decide) x y h

theorem spacing (l : 0 ≤ z) (u : z ≤ (Rank.K (format f):Int)) :
    8*(valZ f (z+1)-valZ f z) ≤ V f := by
  let F := format f
  have b : 0 < Rank.B F := Nat.pow_pos (by decide)
  have a : z.toNat < Rank.B F * ((F.hi-F.lo).toNat+2) := by
    change z ≤ (Rank.K F:Int) at u
    have : 0 < Rank.B F * ((F.hi-F.lo).toNat+2) := Nat.mul_pos b (by omega)
    unfold Rank.K at u; omega
  have e := Nat.div_lt_of_lt_mul a
  have h : (F.hi-F.lo).toNat = f.r+5+f.prec := by simp [F,format,peak]; omega
  have p := pow2_mono (i:=(z.toNat/Rank.B F-1)+3) (j:=f.prec+f.prec)
    (by have := f.large; omega)
  rw [pow2_add,pow2_add,show pow2 3=8 by rfl] at p
  have t (x : Int) (hx : 0 ≤ x) : valZ f x = (Rank.pos F x.toNat:Int) := by
    unfold valZ Rank.val; rw [ite_eq_right (by omega),show x.natAbs=x.toNat by omega]
  rw [t (z+1) (by omega),t z l,show (z+1).toNat = z.toNat + 1 by omega,Rank.pos,
    Int.natCast_add,Int.natCast_pow,show ((2:Nat):Int)=2 by rfl]
  unfold V unit ticks; unfold pow2 at p ⊢; omega

def height (f : Spec) (k z : Int) := valZ f z + Rank.val (format f) (anchorRank f k)
def band (f : Spec) (i : Nat) (k z : Int) :=
  0 ≤ z ∧ z ≤ Z f (top f) ∧ Rank.span (format f) 1 (Z f (10*i+2)) (Z f (10*i+6))
    (2*height f k z)

theorem height_range (a : Anch f k) (z : Int) :
    valZ f z + V f ≤ height f k z ∧ height f k z ≤ valZ f z + 2*V f := by
  have := drift a
  rw [height,val_anchor a,V,Int.add_mul]
  have := Int.mul_le_mul_of_nonneg_right (show k ≤ ticks f by omega) (Int.le_of_lt (unit_pos f))
  have := Int.mul_nonneg a.1 (Int.le_of_lt (unit_pos f)); omega

theorem core_band (a : Anch f k) (h : i < f.r) :
    band f i k (Z f (10*i+3)) := by
  have r : 10*i+6 ≤ top f := by unfold top; omega
  have l := z_codes (f:=f) (n:=10*i+2) (by omega) (by omega)
  have m := z_codes (f:=f) (n:=10*i+3) (by omega) (by omega)
  have u := z_codes (f:=f) (n:=10*i+6) (by omega) (by omega)
  have t := z_codes (f:=f) (n:=top f) (by omega) (by omega)
  have v := Int.mul_pos (ticks_pos f) (unit_pos f)
  change 0 < V f at v
  have g := height_range a (Z f (10*i+3))
  have e : Z f (10*i+3) ≤ Z f (top f) := by
    by_cases w : Z f (top f) < Z f (10*i+3)
    · have := up f w
      have := Int.mul_le_mul_of_nonneg_right (show ((10*i+3:Nat):Int) ≤ top f by omega)
        (Int.le_of_lt v)
      omega
    omega
  have p := up f (show Z f (10*i+2)-1 < Z f (10*i+2) by omega)
  have q := up f (show Z f (10*i+6) < Z f (10*i+6)+1 by omega)
  refine ⟨by omega,e,.inl ?_,.inl ?_⟩ <;>
    simp only [Rank.wall,Int.ofNat_one,Int.mul_one,Int.sub_add_cancel,Int.natCast_add,
      Int.add_mul,valZ] at * <;> omega


theorem band_bounds (a : Anch f k) (h : i < f.r) (b : band f i k z) :
    10*(i*V f) - V f ≤ valZ f z ∧ valZ f z ≤ 10*(i*V f) + 6*V f := by
  have r : 10*i+6 ≤ top f := by unfold top; omega
  have l := z_codes (f:=f) (n:=10*i+2) (by omega) (by omega)
  have u := z_codes (f:=f) (n:=10*i+6) (by omega) (by omega)
  have g := height_range a z
  have v : 0 < V f := Int.mul_pos (ticks_pos f) (unit_pos f)
  have w := spacing (f:=f) (z:=Z f (10*i+2)-1) (by omega) (by omega)
  rw [Int.sub_add_cancel] at w
  have q := spacing (f:=f) (z:=Z f (10*i+6)) (by omega) (by omega)
  obtain ⟨_,_,m,n⟩ := b
  simp only [Rank.wall,Int.ofNat_one,Int.mul_one,Int.sub_add_cancel,Int.natCast_add,
    Int.natCast_mul,show ((10:Nat):Int) = 10 by rfl,Int.add_mul,Int.mul_assoc,valZ] at *
  omega

theorem band_separate {l y : Int} (a : Anch f k) (a' : Anch f l)
    (h : i < f.r) (h' : j < f.r) (b : band f i k z) (b' : band f j l y)
    (n : Next z y) : i=j := by
  have r := band_bounds a h b; have t := band_bounds a' h' b'
  have v : 0 < V f := Int.mul_pos (ticks_pos f) (unit_pos f)
  have topZ := z_codes (f:=f) (n:=top f) (by unfold top; omega) (by omega)
  have e := spacing (f:=f) (z:=z) b.1 (by have := b.2.1; omega)
  have d := spacing (f:=f) (z:=y) b'.1 (by have := b'.2.1; omega)
  have step : valZ f z ≤ valZ f y+V f ∧ valZ f y ≤ valZ f z+V f := by
    unfold Next at n
    rcases (show z=y+1 ∨ y=z+1 ∨ y=z by omega) with w|w|w
    · have := up f (show y < z by omega); rw [w] at *; omega
    · have := up f (show z < y by omega); rw [w] at *; omega
    rw [w]; omega
  by_cases l : i < j
  · have := spaced (d:=V f) (a:=(i:Int)) (b:=(j:Int)) (by omega) (by omega); omega
  by_cases u : j < i
  · have := spaced (d:=V f) (a:=(j:Int)) (b:=(i:Int)) (by omega) (by omega); omega
  omega

end Wiring.Rows.Template
