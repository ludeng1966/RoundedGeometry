import RN32Proof.ShiftIsomorphism
namespace RN
-- Extend the two exterior walls by one sentinel on either side.
def plus (x : Int) := lower (leftOf x 1) (-top-1) (top+1)
theorem plus_spec (x : Int) :
    -top-1 ≤ plus x ∧ plus x ≤ top+1 ∧
    ∀ k, -top-1 ≤ k → k ≤ top → (k < plus x ↔
      2*x > wall2 k ∨ (2*x = wall2 k ∧ k%2 ≠ 0)) := by
  have m : ∀ i j, i ≤ j → leftOf x 1 i → leftOf x 1 j := by
    intro i j h t
    by_cases e : i = j
    · exact e ▸ t
    have := wall_inc (show i < j by omega)
    simp only [leftOf,decide_eq_true_eq,Int.mul_one] at *
    omega
  obtain ⟨a,b,c⟩ := lower_spec _ m (-top-1) (top+1) (by decide)
  refine ⟨a,b,?_⟩
  intro k l h
  have v := c k l (by omega)
  simp only [leftOf,decide_eq_true_eq,Int.mul_one] at v
  unfold plus; omega

theorem plus_mono {x y : Int} (h : x ≤ y) : plus x ≤ plus y := by
  obtain ⟨_,a,f⟩ := plus_spec x
  obtain ⟨b,_,g⟩ := plus_spec y
  by_cases e : plus y ≤ top
  · have := f _ b e; have := g _ b e; omega
  · omega

theorem cut_iff (r t : Seg) (hr : r.live) (a : Valid t.a) (b : Valid t.b)
    (i j : Int) (lo : r.a ≤ i) (hi : i ≤ r.b) :
    (boundary r j (t.a-1) ≤ i ∧ i ≤ boundary r j t.b - 1) ↔
    (t.a ≤ plus (q i+q j) ∧ plus (q i+q j) ≤ t.b) := by
  have f := (plus_spec (q i+q j)).2.2
  have u := f (t.a-1) (by unfold Valid at a; omega) (by unfold Valid at a; omega)
  have v := f t.b (by unfold Valid at b; omega) b.2
  have low := boundary_spec r (t.a-1) hr j i lo hi
  have high := boundary_spec r t.b hr j i lo hi
  dsimp only at low high
  omega

theorem nearest (x d : Int) (hd : 0 < d) (i : Int) (hi : Valid i) :
    let k := round x d
    (x-q k*d).natAbs ≤ (x-q i*d).natAbs ∧
    ((x-q k*d).natAbs = (x-q i*d).natAbs → i ≠ k → k%2 = 0) := by
  intro k
  obtain ⟨⟨l,h⟩,f⟩ := round_spec x d hd
  obtain ⟨u,v⟩ := hi
  change -top ≤ k at l
  change k ≤ top at h
  change ∀ j, -top ≤ j → j < top → (k ≤ j ↔ _) at f
  by_cases e : k = i
  · subst i; simp
  by_cases r : k < i
  · have t := (f k l (by omega)).mp (Int.le_refl _)
    unfold wall2 at t
    rw [Int.add_mul] at t
    have a := Int.mul_lt_mul_of_pos_right (strict (show k < k+1 by omega)) hd
    have b : q (k+1)*d ≤ q i*d := by
      by_cases z : k+1 = i
      · rw [z]; omega
      · have := Int.mul_lt_mul_of_pos_right (strict (show k+1 < i by omega)) hd
        omega
    omega
  · have t := f (k-1) (by omega) (by omega)
    unfold wall2 at t
    rw [show k-1+1 = k by omega,Int.add_mul] at t
    have a := Int.mul_lt_mul_of_pos_right (strict (show k-1 < k by omega)) hd
    have b : q i*d ≤ q (k-1)*d := by
      by_cases z : k-1 = i
      · rw [z]; omega
      · have := Int.mul_lt_mul_of_pos_right (strict (show i < k-1 by omega)) hd
        omega
    omega

theorem quantized_shift {E Q : Int → Int} {lo hi l p a b s threshold : Int}
    (rule : ∀ j i, lo ≤ i → i ≤ hi → (threshold ≤ Q (q i+q j) ↔ E j ≤ i))
    (bounds : ∀ j, lo ≤ E j ∧ E j ≤ hi+1)
    (mon : ∀ x y, x ≤ y → Q x ≤ Q y)
    (al : E l = a) (bh : E (l+2*p) = b) (hs : a-b = 2*s)
    (pp : 0 < p) (ps : 0 < s) (lb : lo < b) (ub : a < hi)
    (x : bin (b-1) = bin (a+1)) (y : bin l = bin (l+2*p))
    (eq : s * stride (expn (b-1).natAbs) = p * stride (expn l.natAbs)) :
    E (l+p) = a-s ∧ ∀ j, l ≤ j → j ≤ l+p →
      b-1 ≤ E j-1-s ∧ E j+1 ≤ a+1 ∧ E (j+p) = E j-s := by
  have anti : Anti E := by
    intro i j ij
    by_cases e : i = j
    · rw [e]; omega
    have v := strict (show i < j by omega)
    have u := bounds i; have w := bounds j
    by_cases h : E i ≤ hi
    · have := (rule i (E i) u.1 h).mpr (Int.le_refl _)
      have := mon (q (E i)+q i) (q (E i)+q j) (by omega)
      exact (rule j (E i) u.1 h).mp (by omega)
    · omega
  exact shift_cut (test:=fun t => threshold ≤ Q t) rule anti al bh hs pp ps lb ub x y eq
end RN
