import RN32Proof.Amalg
namespace RN
theorem append_endpoint (r : Seg) (hr : r.live) (threshold u : Int) (hu : u = 0 ∨ u = 1)
    (l h p k a b s : Int) (al : boundary r l threshold - u = a)
    (bh : boundary r h threshold - u = b)
    (kp : 2 ≤ k) (len : h-l = k*p) (hs : a-b = k*s) (pp : 0 < p) (ps : 0 ≤ s)
    (y : bin l = bin h)
    (guarded : s ≠ 0 → r.a < b ∧ a < r.b ∧ bin (b-1) = bin (a+1) ∧
      s*(q b-q (b-1)) = p*(q (l+1)-q l)) :
    ∀ j, l ≤ j → j ≤ l+p →
      boundary r (j+(h-l-p)) threshold - u = boundary r j threshold - u - (k-1)*s := by
  let E := fun j => boundary r j threshold - u
  have m : Anti E := fun i j t => Int.sub_le_sub_right (boundary_anti r threshold hr i j t) u
  have small : 2*p ≤ h-l := by rw [len]; exact Int.mul_le_mul_of_nonneg_right kp (by omega)
  have shift : 2*s ≤ a-b := by rw [hs]; exact Int.mul_le_mul_of_nonneg_right kp ps
  have ds : (k-1)*s = a-b-s := by rw [Int.sub_mul,Int.one_mul,hs]
  intro j t v
  change E (j+(h-l-p)) = E j - (k-1)*s
  change E l = a at al
  change E h = b at bh
  by_cases zero : s = 0
  · rw [zero,Int.mul_zero] at hs
    have e : E l = E h := by omega
    rw [stationary m e (j:=j+(h-l-p)) (by omega) (by omega),stationary m e t (by omega)]
    omega
  obtain ⟨lb,ub,x,eq⟩ := guarded zero
  have reduce (a b : Int) : a+b-a = b := by omega
  rw [affine (j:=b) x (by omega) (by omega), affine (j:=l+1) y (by omega) (by omega),
      show b-(b-1) = 1 by omega,show l+1-l = 1 by omega,Int.one_mul,Int.one_mul,
      reduce,reduce] at eq
  have moveE (z D T : Int) (lo : l ≤ z) (hi : z+D ≤ h) (pd : 0 ≤ D) (pt : 0 ≤ T)
      (minE : b+T ≤ E z) (maxE : E z ≤ a)
      (bal : T * stride (expn (b-1).natAbs) = D * stride (expn l.natAbs)) :
      E (z+D) = E z-T := by
    have same (i : Int) (c : E z+u-1 ≤ i) (d : i ≤ E z+u) :
        boundary r (z+D) threshold ≤ i-T ↔ boundary r z threshold ≤ i := by
      rw [← boundary_spec r threshold hr _ _ (by omega) (by omega),
          ← boundary_spec r threshold hr z i (by omega) (by omega)]
      have cancelD : q (i-T)+q (z+D) = q i+q z := by
        rw [affine (j:=i-T) x (by omega) (by omega),affine (j:=z+D) y (by omega) hi,
            affine (j:=i) x (by omega) (by omega),affine (j:=z) y lo (by omega)]
        rw [show i-T-(b-1) = i-(b-1)-T by omega,show z+D-l = z-l+D by omega,
          Int.sub_mul,Int.add_mul,bal]
        omega
      rw [cancelD]
    have := same (E z+u) (by omega) (by omega)
    have := same (E z+u-1) (by omega) (by omega)
    unfold E at *
    omega
  have := moveE l p s (by omega) (by omega) (by omega) ps (by omega) (by omega) eq
  have := m l j t
  have := m j (l+p) v
  apply moveE j (h-l-p) ((k-1)*s) t (by omega) (by omega) (by omega) (by omega) (by omega)
  rw [len,show k*p-p = (k-1)*p by rw [Int.sub_mul,Int.one_mul],Int.mul_assoc,eq,Int.mul_assoc]

theorem cut_antiD (s : Stmt) (o : Bool) (d w : Nat)
    (hr : (s.axes[d]!.span o).live) (i j : Int) (h : i ≤ j) :
    (cut s o d w j).a ≤ (cut s o d w i).a ∧ (cut s o d w j).b ≤ (cut s o d w i).b :=
  ⟨boundary_anti _ _ hr i j h,Int.sub_le_sub_right (boundary_anti _ _ hr i j h) 1⟩

theorem stationary_rod (s : Stmt) (o : Bool) (d w : Nat)
    (hr : (s.axes[d]!.span o).live) {l h : Int}
    (e : cut s o d w l = cut s o d w h) (j : Int) (u : l ≤ j) (v : j ≤ h) :
    cut s o d w j = cut s o d w l := by
  have a := cut_antiD s o d w hr l j u
  have b := cut_antiD s o d w hr j h v
  rw [← e] at b
  generalize cut s o d w j = X at *
  generalize cut s o d w l = Y at *
  cases X; cases Y; grind

theorem cross_exclusion (s : Stmt) (o : Bool) (d u v : Nat)
    (hr : (s.axes[d]!.span o).live) {l h : Int}
    (sep : (cut s o d u h).a > (cut s o d u l).b ∨
      (cut s o d v h).a > (cut s o d v l).b ∨
      (cut s o d u l).b+2 ≤ (cut s o d v h).a ∨
      (cut s o d v l).b+2 ≤ (cut s o d u h).a)
    {i j : Int} (a : l ≤ i) (b : i ≤ h) (c : l ≤ j) (e : j ≤ h)
    (x : (cut s o d u i).live) (y : (cut s o d v j).live) :
    ¬ near (cut s o d u i) (cut s o d v j) := by
  have := cut_antiD s o d u hr l i a
  have := cut_antiD s o d u hr i h b
  have := cut_antiD s o d v hr l j c
  have := cut_antiD s o d v hr j h e
  simp only [near,Bool.and_eq_true,decide_eq_true_eq,Seg.live] at *
  omega
end RN