import Unified.PromiseMachine

/-! Bounds for the integer numerators and denominators of rational
coordinates. These do not depend on canonical cancellation, although
the same bounds are proved to hold for Lean's reduced rationals. -/
open Lean.Grind Std RN
namespace Unified
namespace Rails
namespace Endpoint
namespace Upper

open Wiring
attribute [local instance] Semiring.natCast Ring.intCast
variable {n m : Nat} {q r : Rat} {a b : Int}


def Small (n : Nat) (q : Rat) :=
  ∃ a b : Int, 0 < b ∧ a.natAbs ≤ 2^n ∧ b.natAbs ≤ 2^n ∧ (a:Rat) = q*(b:Rat)

theorem Small.mono (h : Small n q) (le : n ≤ m) : Small m q := by
  obtain ⟨a,b,g,u,v,w⟩ := h
  have s := Nat.pow_le_pow_right (n:=2) (by decide) le
  exact ⟨a,b,g,Nat.le_trans u s,Nat.le_trans v s,w⟩

theorem Small.fraction (hb : 0 < b) (la : a.natAbs ≤ 2^n) (lb : b.natAbs ≤ 2^n) :
    Small n (Rat.divInt a b) := by
  have p := Rat.intCast_pos.mpr hb
  refine ⟨a,b,hb,la,lb,?_⟩
  rw [Rat.divInt_eq_div,Field.div_mul_cancel (by grind)]

theorem Small.reduced (h : Small n q) :
    q.num.natAbs ≤ 2^n ∧ q.den ≤ 2^n := by
  obtain ⟨u,v,p,a,b,e⟩ := h
  have pos := Rat.intCast_pos.mpr p
  have eq : Rat.divInt u v = q := by
    rw [Rat.divInt_eq_div]
    apply cancel_mul pos
    rw [Field.div_mul_cancel (by grind),e]
  rw [← eq,Rat.num_divInt,Rat.den_divInt,Int.sign_eq_one_of_pos p,Int.one_mul,
    Int.natAbs_ediv_of_dvd (Int.gcd_dvd_right v u),ite_eq_right (by omega)]
  exact ⟨Nat.le_trans (Nat.div_le_self ..) a,Nat.le_trans (Nat.div_le_self ..) b⟩

theorem Small.integer (u : a.natAbs ≤ 2^n) : Small n (a:Rat) :=
  ⟨a,1,by decide,u,by have := n_plus_one n; change 1 ≤ _; omega,by simp⟩

theorem Small.one : Small 0 1 := by
  simpa using Small.integer (n:=0) (a:=1) (by decide)

theorem Small.zero : Small 0 0 := by
  simpa using Small.integer (n:=0) (a:=0) (by decide)

theorem nat_prod {x y : Int} (a : x.natAbs ≤ 2^n) (b : y.natAbs ≤ 2^m) :
    (x*y).natAbs ≤ 2^(n+m) := by
  rw [Int.natAbs_mul,Nat.pow_add]
  exact Nat.mul_le_mul a b

theorem Small.mul (a : Small n q) (b : Small m r) : Small (n+m) (q*r) := by
  obtain ⟨x,y,p,u,v,g⟩ := a
  obtain ⟨i,j,l,s,t,h⟩ := b
  refine ⟨x*i,y*j,Int.mul_pos p l,nat_prod u s,nat_prod v t,?_⟩
  rw [Rat.intCast_mul,Rat.intCast_mul,g,h]; grind

theorem Small.neg (a : Small n q) : Small n (-q) := by
  obtain ⟨x,y,p,u,v,g⟩ := a
  exact ⟨-x,y,p,by rwa [Int.natAbs_neg],v,by rw [Rat.intCast_neg,g]; grind⟩

theorem Small.add (a : Small n q) (b : Small m r) : Small (n+m+1) (q+r) := by
  obtain ⟨x,y,p,u,v,g⟩ := a
  obtain ⟨i,j,l,s,t,h⟩ := b
  refine ⟨x*j+y*i,y*j,Int.mul_pos p l,?_,?_,?_⟩
  · have := nat_prod u t; have := nat_prod v s
    have := Int.natAbs_add_le (x*j) (y*i)
    rw [Nat.pow_succ]; omega
  · have := nat_prod v t
    rw [Nat.pow_succ]; omega
  rw [Rat.intCast_add,Rat.intCast_mul,Rat.intCast_mul,Rat.intCast_mul,g,h]; grind

theorem Small.sub (a : Small n q) (b : Small m r) : Small (n+m+1) (q-r) := by
  rw [Ring.sub_eq_add_neg]; exact a.add b.neg

theorem Small.half (a : Small n q) : Small (n+1) (q/2) := by
  obtain ⟨x,y,p,u,v,g⟩ := a
  refine ⟨x,y*2,Int.mul_pos p (by decide),?_,nat_prod v (b:=by decide),?_⟩
  · rw [Nat.pow_succ]; omega
  rw [Rat.intCast_mul,Rat.intCast_ofNat,g]
  grind


variable {F : Rank.Format} {k : Int}

theorem unit_small (p : formatCharge F ≤ n) : Small n (unitOf Rat F) := by
  let u := (F.lo-(F.p:Int)).toNat
  let v := (-(F.lo-(F.p:Int))).toNat
  have x : u ≤ n := by unfold u; unfold formatCharge at p; omega
  have y : v ≤ n := by unfold v; unfold formatCharge at p; omega
  have g := Small.fraction (a:=(2:Int)^u) (b:=(2:Int)^v) (n:=n)
    (Int.pow_pos (by decide))
    (by rw [Int.natAbs_pow]; exact Nat.pow_le_pow_right (by decide) x)
    (by rw [Int.natAbs_pow]; exact Nat.pow_le_pow_right (by decide) y)
  rw [Rat.divInt_eq_div,Rat.intCast_pow,Rat.intCast_pow,Rat.intCast_ofNat] at g
  exact g

theorem rank_width (p : formatCharge F ≤ n)
    (l : -limit F-1 ≤ k) (h : k ≤ limit F+1) : (Rank.val F k).natAbs ≤ 2^n := by
  have u : Rank.pos F (Rank.K F+1) ≤ 2^n := by
    rw [Rank.extreme,Rank.B,← Nat.pow_add]
    apply Nat.pow_le_pow_right (by decide)
    have := F.prec; have := F.valid
    unfold formatCharge at p; omega
  let t := ((Rank.K F+1:Nat):Int)
  have tv : Rank.val F t = (Rank.pos F (Rank.K F+1):Int) := by
    unfold t
    rw [Rank.val,ite_eq_right (by omega),Int.natAbs_natCast]
  have mono (i j : Int) (m : i ≤ j) : Rank.val F i ≤ Rank.val F j := by
    by_cases s : i=j
    · rw [s]; omega
    have := Rank.increasing F (d:=1) (by decide) i j (by omega)
    simp only [Rank.center,Int.natCast_one,Int.mul_one] at this; omega
  unfold limit at l h
  have a := mono (-t) k (by unfold t; omega)
  have b := mono k t (by unfold t; omega)
  rw [Rank.odd,tv] at a
  rw [tv] at b
  omega

theorem value_small (p : formatCharge F ≤ n)
    (l : -limit F-1 ≤ k) (h : k ≤ limit F+1) : Small (2*n+1) (value F k) := by
  have t : (code F k).natAbs ≤ 2^(n+1) := by
    rw [code_eq,Int.natAbs_mul,show (2:Int).natAbs=2 by rfl,Nat.pow_succ]
    have := rank_width p l h; omega
  rw [show 2*n+1=n+1+n by omega]
  exact (Small.integer t).mul (unit_small p)

theorem cut_small (p : formatCharge F ≤ n)
    (l : -limit F-1 ≤ k) (h : k ≤ limit F) : Small (4*n+4) (Unified.cut F k) :=
  (((value_small p l (by omega)).add
    (value_small (k:=k+1) p (by omega) (by omega))).half).mono (by omega)

theorem axis_small (p : formatCharge F ≤ n)
    (a : Small n q) (b : Small n r) {z : Rat} (h : z ∈ axisCuts F q r) : Small (4*n+4) z := by
  rcases (axis_exact ..).mp h with rfl|rfl|⟨_,l,u,_,_,rfl⟩
  · exact a.mono (by omega)
  · exact b.mono (by omega)
  exact cut_small p l u

theorem sample_small {w : List Rat} (h : ∀ x ∈ w, Small n x) (p : q ∈ samplesD w) :
    Small (2*n+2) q := by
  simp only [samplesD,List.mem_cons,List.mem_append,List.mem_map,List.mem_flatMap] at p
  rcases p with rfl | (((m | ⟨x,m,rfl⟩) | ⟨x,m,rfl⟩) | ⟨x,m,y,k,rfl⟩)
  · exact Small.zero.mono (by omega)
  · exact (h q m).mono (by omega)
  · exact ((h x m).sub Small.one).mono (by omega)
  · exact ((h x m).add Small.one).mono (by omega)
  exact (((h x m).add (h y k)).half).mono (by omega)

end Upper

end Endpoint
end Rails
end Unified
