import GuardMotion

namespace Wiring.Phase.Guards
open Rank
open Frame (pow2 pos2 pow2_mono pow2_add pow2_step)
variable {F : Format} {x y i j : Int} {c : Rule} {top e n : Nat}

theorem anchor_bound (F : Format) (i : Int) (h : level F i + 1 ≤ n) :
    -2*((B F:Int)*pow2 n) ≤ tick F i ∧ tick F i ≤ 2*((B F:Int)*pow2 n) := by
  obtain ⟨m,sz,nonneg,_,v⟩ := tick_form F i
  have k := Int.mul_le_mul_of_nonneg_left (pow2_mono h) nonneg
  have t := Int.mul_le_mul_of_nonneg_right (Int.le_of_lt sz) (Int.le_of_lt (pos2 n))
  have z := Int.mul_nonneg nonneg (Int.le_of_lt (pos2 (level F i+1)))
  rw [unit] at v
  rw [Int.mul_assoc] at t
  omega

theorem target_bound (F : Format) (i : Int) (h : level F i = n+1) :
    pow2 n ∣ tick F i ∧
    (4*((B F:Int)*pow2 n) ≤ tick F i ∨ tick F i ≤ -4*((B F:Int)*pow2 n)) := by
  obtain ⟨m,_,_,g,v⟩ := tick_form F i
  have k := Int.mul_le_mul_of_nonneg_right (g (by omega)) (Int.le_of_lt (pos2 n))
  rw [unit,h,pow2_step,pow2_step,Int.mul_left_comm m,Int.mul_left_comm m] at v
  rcases v with e|e
  · rw [e]
    exact ⟨⟨4*m,by rw [Int.mul_comm _ (4*m),Int.mul_assoc]; omega⟩,by omega⟩
  rw [e]
  exact ⟨⟨-(4*m),by rw [Int.mul_comm _ (-(4*m)),Int.neg_mul,Int.mul_assoc]; omega⟩,by omega⟩

/-- A changing cut yields an actual threshold between the two anchors.
The tie bit decides which side includes that threshold. -/
theorem crossing (ord : x ≤ y) (mv : rankAt F c x ≠ rankAt F c y) :
    ∃ z, rankAt F c y ≤ z ∧ z ≤ rankAt F c x+1 ∧
      x + tick F z < threshold F c.w ∧ threshold F c.w ≤ y + tick F z := by
  have a := anti F c ord
  obtain ⟨_,_,u,g⟩ := locate_ok F c x
  obtain ⟨_,l,_,f⟩ := locate_ok F c y
  have k : last F c y < last F c x := by unfold rankAt at mv a; omega
  have t := g (last F c y+1) (by omega) (by omega)
  have w := f (last F c y+1) (by omega) (by omega)
  have := bounds c F x; have := bounds c F y
  exact ⟨last F c y+1,by omega,by omega,by omega,by omega⟩

theorem frozen (ord : i ≤ j)
    (low : level F i+1 ≤ n) (high : level F j+1 ≤ n)
    (eq : tag F c.axis (rankAt F c (tick F j)) = tag F c.axis (rankAt F c (tick F i)))
    (scale : level F (rankAt F c (tick F j)) = n+1)
    (same : ∀ d, pow2 n ∣ d →
      (tick F i < d ↔ tick F j < d) ∧ (tick F i = d ↔ tick F j = d)) :
    rankAt F c (tick F i) = rankAt F c (tick F j) := by
  have u := tick_mono F ord
  have v := anti F c u
  by_cases p : rankAt F c (tick F i) = rankAt F c (tick F j)
  · exact p
  have g := collar (range F c _).1 (range F c _).2 (by omega) eq
  obtain ⟨z,l,r,a,b⟩ := crossing u p
  have m := (same_level (g.all z (by omega) (by omega))).symm.trans scale
  obtain ⟨div,large⟩ := target_bound F z m
  let d := wall F 1 c.w - tick F z
  rw [threshold_eq] at a b
  have between : tick F i ≤ d ∧ d ≤ tick F j := by
    unfold d; split at a <;> split at b <;> omega
  have := anchor_bound F i low; have := anchor_bound F j high
  have hit : pow2 n ∣ d :=
    grid_threshold F n c.w _ _ div large (by unfold Frame.pow2 at *; omega) (by unfold d; omega)
  have := same d hit
  unfold d at *
  split at a <;> split at b <;> omega

def periodSteps (e top : Nat) := 2*2^(top-e)

theorem period_pos (e top : Nat) : 0 < periodSteps e top :=
  Nat.mul_pos (by decide) (Nat.pow_pos (by decide))

theorem period_tick (h : e ≤ top) :
    (periodSteps e top:Int) * unit e = 2*unit top := by
  rw [periodSteps,Int.natCast_mul,Int.natCast_pow,show ((2:Nat):Int)=2 from rfl,
    Int.mul_assoc]
  change 2*(pow2 (top-e)*pow2 (e+1)) = _
  rw [← pow2_add,show top-e+(e+1)=top+1 by omega]
  rfl

theorem aligned (h : e ≤ top) : ∃ m : Int, 2*unit top = (2*m)*unit e :=
  ⟨pow2 (top-e),by rw [Int.mul_assoc,unit,unit,← pow2_add,show top-e+(e+1)=top+1 by omega]⟩

theorem width (h : e ≤ n+1) {m : Nat} (w : m < 2*periodSteps e (n+1)) :
    (m:Int)*unit e < 16*pow2 n := by
  have t := Int.mul_lt_mul_of_pos_right
    (show (m:Int) < 2*(periodSteps e (n+1):Int) by omega) (unit_pos e)
  rw [Int.mul_assoc,period_tick h,show unit (n+1) = 2*(2*pow2 n) by rw [unit,pow2_step,pow2_step]] at t
  omega

end Wiring.Phase.Guards
