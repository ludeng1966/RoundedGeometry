import PhaseStorage

/-! Magnitudes in the nested bisections. Using fast and code avoids
the recursively defined rank sum. All comparisons still use the exact
physical tie rule. -/
open Unified
namespace Wiring.Phase.Guards.Front.Cost
open Unified.Rails.Endpoint Unified.Rails.Endpoint.Upper
open Wiring.Phase.Slices
variable {I : Instance} {s : Bits.Stream} {n : Nat} {σ : Bool} {F : Rank.Format}
variable {c : Rule} {i j k : Nat} {r : Int}

def LegalRule (F : Rank.Format) (c : Rule) :=
  -Unified.limit F ≤ c.axis.a ∧ c.axis.b ≤ Unified.limit F ∧
  -Unified.limit F-1 ≤ c.w ∧ c.w ≤ Unified.limit F

theorem rule_ok (ok : I.Legal) (m : c ∈ (extract I).rules) :
    LegalRule (fmt I) c := by
  obtain ⟨w,h,t⟩ := List.mem_flatMap.mp m
  obtain ⟨u,v,rfl,a,b⟩ := (legal_parts ok).2.1 w h
  simp only [rows,List.mem_cons,List.not_mem_nil,or_false] at t
  have p := bounds ok 1; have q := bounds ok 2
  simp only [GuardAt,Frame.FiniteRank] at a b
  rcases t with rfl|rfl|rfl|rfl <;>
    simp only [LegalRule,lo,hi,Unified.limit] <;> omega

theorem locate_width (h : formatCharge F ≤ n) (m : LegalRule F c) (y : Int) :
    steps c.axis.len ≤ n+1 ∧ (locate F c y).2 ≤ n+1 ∧
    (rankAt F c y).natAbs ≤ Rank.K F+1 ∧ level F (rankAt F c y) ≤ n+1 := by
  have a := rank_limit h
  have b := range F c y
  have u := (locate_ok F c y).1
  unfold LegalRule Unified.limit at m
  have v := steps_bound (n:=n) (m:=c.axis.len) (by unfold Axis.len; rw [Nat.pow_succ]; omega)
  have t : (rankAt F c y).natAbs ≤ Rank.K F+1 := by omega
  have z := block_limit h t
  unfold level; exact ⟨v,Nat.le_trans u v,t,by omega⟩

theorem tick_width (h : formatCharge F ≤ n) (a : r.natAbs ≤ Rank.K F+1) :
    (fast F r).natAbs ≤ 2^n ∧ (tick F r).natAbs ≤ 2^(n+1) ∧
    (code F r).natAbs ≤ 2^(n+1) := by
  have v := rank_width (k:=r) h (by unfold Unified.limit; omega) (by unfold Unified.limit; omega)
  rw [tick,fast_eq,code_eq,Nat.pow_succ]
  omega

theorem threshold_width (h : formatCharge F ≤ n) (m : LegalRule F c) :
    (threshold F c.w).natAbs ≤ 2^(n+2) := by
  unfold LegalRule Unified.limit at m
  have a := (tick_width h (r:=c.w) (by omega)).1
  have b := (tick_width h (r:=c.w+1) (by omega)).1
  have p := n_plus_one n
  unfold threshold
  rw [Nat.pow_succ,Nat.pow_succ]
  split <;> omega

theorem anchor_width (ok : I.Legal) (l : j ≤ lengthY I) :
    (kRank I j).natAbs ≤ Rank.K (fmt I)+1 := by
  have a := bounds ok 0; have b := (box I 0).valid
  unfold lengthY H at l
  rw [rank_def]; omega

theorem comparison_width (h : readBits3 s = some I) (ok : I.Legal)
    (m : c ∈ (extract I).rules) (l : j ≤ lengthY I) (idx : k < c.axis.len) :
    let g := extract I
    (g.Y j + tick g.fmt (c.axis.a+k)).natAbs ≤ 2^(s.length+2) ∧
    (threshold g.fmt c.w).natAbs ≤ 2^(s.length+2) ∧
    (g.pos c j).natAbs ≤ Rank.K g.fmt+1 ∧ g.scale c j ≤ s.length+1 := by
  have p : formatCharge (fmt I) ≤ s.length := read_charge h 0
  have r := rule_ok ok m
  have a := (tick_width p (anchor_width ok l)).2.1
  refine ⟨?_,threshold_width p r,(locate_width p r _).2.2⟩
  unfold LegalRule Unified.limit at r
  unfold Axis.len at idx
  have b := (tick_width p (r:=c.axis.a+k) (by omega)).2.1
  change (tick (fmt I) (kRank I j) + tick (fmt I) (c.axis.a+k)).natAbs ≤ _
  rw [Nat.pow_succ]; omega

theorem small_bands (h : formatCharge F ≤ n) (a : r.natAbs ≤ Rank.K F+1) :
    (band F r).natAbs ≤ n+3 := by
  have l := block_limit h a
  unfold band
  generalize r.natAbs / Rank.B F = m at l ⊢
  repeat' first | omega | split

theorem tag_width (h : formatCharge F ≤ n) (m : LegalRule F c) (r : Int) :
    (tag F c.axis r).natAbs ≤ 7*(n+4) := by
  unfold LegalRule Unified.limit at m
  have t := c.axis.valid
  have l := small_bands h (r:=c.axis.a) (by omega)
  have u := small_bands h (r:=c.axis.b) (by omega)
  have b (i : Int) := shade_bounds F c.axis i
  have := b (r-3); have := b (r-2); have := b (r-1); have := b r
  have := b (r+1); have := b (r+2); have := b (r+3)
  unfold tag; omega

theorem level_width (h : readBits3 s = some I) (ok : I.Legal) {a n d : Nat}
    (m : d ∈ (extract I).levelsAt a n) : d ≤ s.length+1 := by
  obtain ⟨c,k,_,_,rfl⟩ := ((Input.active_levels _ _ _).2.1 _).mp m
  exact (locate_width (read_charge h 0) (rule_ok ok k) _).2.2.2

theorem period_width {e t n : Nat} (h : t ≤ n+1) :
    periodSteps e t ≤ 2^(n+2) := by
  rw [periodSteps,Nat.pow_succ,Nat.mul_comm]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))

theorem cut_width (p : formatCharge F ≤ n) (l : -Unified.limit F-1 ≤ r) (u : r ≤ Unified.limit F) :
    FitsRat (4*n+4) (Unified.cut F r) :=
  (cut_small p l u).reduced

theorem quick_width {x : Rat} (p : formatCharge F ≤ n) (a : Small n x)
    (l : -Unified.limit F-1 ≤ r) (u : r ≤ Unified.limit F) :
    let d := unitOf Rat F
    let h := 2*x.num*(d.den:Int)
    let t := (x.den:Int)*d.num
    let v := (code F r+code F (r+1))*t
    h.natAbs ≤ 2^(2*n+1) ∧ t.natAbs ≤ 2^(2*n) ∧ v.natAbs ≤ 2^(3*n+2) := by
  have g := (unit_small p).reduced
  have m := a.reduced
  have t := nat_prod (x:=(x.den:Int)) (n:=n) (by simpa using m.2) g.1
  have h := nat_prod (x:=x.num) (y:=((unitOf Rat F).den:Int)) (m:=n) m.1 (by simpa using g.2)
  unfold Unified.limit at l u
  have b := (tick_width p (r:=r) (by omega)).2.2
  have c := (tick_width p (r:=r+1) (by omega)).2.2
  have e : (code F r+code F (r+1)).natAbs ≤ 2^(n+2) := by rw [Nat.pow_succ]; omega
  rw [show 3*n+2=n+2+(n+n) by omega,show 2*n=n+n by omega]
  refine ⟨?_,t,nat_prod e t⟩
  rw [Int.mul_assoc,Nat.pow_succ]; omega

end Wiring.Phase.Guards.Front.Cost
