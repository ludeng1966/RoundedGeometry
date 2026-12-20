namespace RN
def top : Int := 2139095039
def Valid (i : Int) := -top ≤ i ∧ i ≤ top
abbrev Rank := {i : Int // Valid i}
def expn (n : Nat) := n / 8388608
def stride (e : Nat) : Int := 2 ^ max 1 e
def coeff (n : Nat) : Int :=
  if expn n = 0 then n else 8388608 + (n % 8388608 : Nat)
def mag (n : Nat) := coeff n * stride (expn n)
def q (i : Int) := if i < 0 then -mag i.natAbs else mag i.natAbs
def bin (i : Int) : Int :=
  if i < 0 then -(1 + (expn i.natAbs : Int)) else 1 + (expn i.natAbs : Int)
def wall2 (i : Int) := q i + q (i+1)

theorem plusOne (x y : Int) : (x+1)*y = x*y+y := by rw [Int.add_mul, Int.one_mul]
theorem mag_step (n : Nat) : mag (n+1) = mag n + stride (expn n) := by
  unfold mag
  by_cases h : expn (n+1) = expn n
  · rw [h, ← plusOne]
    congr 1
    unfold coeff expn at *
    split <;> split <;> omega
  · have e : expn (n+1) = expn n + 1 := by unfold expn at *; omega
    have a : coeff (n+1) = 8388608 := by unfold coeff expn at *; split <;> omega
    rw [a, e, ← plusOne]
    by_cases z : expn n = 0
    · have b : coeff n = 8388607 := by unfold coeff expn at *; split <;> omega
      rw [z,b]; rfl
    · have b : coeff n = 16777215 := by unfold coeff expn at *; split <;> omega
      unfold stride
      rw [b, Nat.max_eq_right (by omega), Nat.max_eq_right (by omega), Int.pow_succ]
      grind

theorem step (i : Int) : q (i+1) = q i +
    stride (expn (if i < 0 then (i+1).natAbs else i.natAbs)) := by
  unfold q
  by_cases h : i < 0
  · rw [ite_eq_left h, ite_eq_left h, show i.natAbs = (i+1).natAbs + 1 by omega, mag_step]
    split
    · omega
    · have a : mag (i+1).natAbs = 0 := by rw [show (i+1).natAbs = 0 by omega]; rfl
      omega
  · rw [ite_eq_right h, ite_eq_right h, ite_eq_right (by omega), show (i+1).natAbs = i.natAbs + 1 by omega, mag_step]

theorem strict {a b : Int} (h : a < b) : q a < q b := by
  have inc (k : Int) : q k < q (k+1) := by
    rw [step]; have pos (e : Nat) : 0 < stride e := Int.pow_pos (by decide)
    exact Int.lt_add_of_pos_right _ (pos _)
  suffices ∀ n : Nat, q a < q (a + n + 1) by
    simpa only [show a + ((b-a-1).toNat : Int) + 1 = b by omega] using this (b-a-1).toNat
  intro n
  induction n with
  | zero => simpa using inc a
  | succ n ih =>
    rw [Int.natCast_succ, ← Int.add_assoc]
    exact Int.lt_trans ih (inc _)

theorem affine {l j h : Int} (hb : bin l = bin h) (lo : l ≤ j) (hi : j ≤ h) :
    q j = q l + (j-l) * stride (expn l.natAbs) := by
  have he : expn j.natAbs = expn l.natAbs := by
    unfold bin expn at *; split at hb <;> split at hb <;> omega
  unfold q mag
  rw [he]
  have hc : coeff j.natAbs - coeff l.natAbs = (j.natAbs : Int) - l.natAbs := by
    unfold coeff expn at *; split <;> split <;> omega
  split <;> split
  · have : coeff l.natAbs = coeff j.natAbs + (j-l) := by omega
    rw [this, Int.add_mul]; omega
  · unfold bin at hb; split at hb <;> split at hb <;> omega
  · unfold bin at hb; split at hb <;> split at hb <;> omega
  · have : coeff j.natAbs = coeff l.natAbs + (j-l) := by omega
    rw [this, Int.add_mul]

def lower (p : Int → Bool) (a b : Int) : Int :=
  if a < b then
    let m := (a+b)/2
    if p m then lower p a m else lower p (m+1) b
  else a
termination_by (b-a).toNat
decreasing_by all_goals omega

theorem lower_spec (p : Int → Bool) (mono : ∀ i j, i ≤ j → p i → p j)
    (a b : Int) (ab : a ≤ b) :
    a ≤ lower p a b ∧ lower p a b ≤ b ∧
    ∀ i, a ≤ i → i < b → (p i ↔ lower p a b ≤ i) := by
  induction a,b using lower.induct p with
  | case1 a b h m hm ih =>
    rw [lower, ite_eq_left h]; dsimp only; rw [ite_eq_left hm]
    dsimp [m] at ih
    obtain ⟨u,v,w⟩ := ih (by omega)
    refine ⟨u,by omega,?_⟩
    intro i ai ib
    by_cases t : i < m
    · exact w _ ai t
    · exact iff_of_true (mono m i (by omega) hm) (by omega)
  | case2 a b h m hm ih =>
    rw [lower, ite_eq_left h]; dsimp only; rw [ite_eq_right hm]
    dsimp [m] at ih
    obtain ⟨u,v,w⟩ := ih (by omega)
    refine ⟨by omega,v,?_⟩
    intro i ai ib
    by_cases t : m < i
    · exact w _ (by omega) ib
    · exact iff_of_false (fun k => hm (mono i m (by omega) k)) (by omega)
  | case3 a b h => rw [lower, ite_eq_right h]; exact ⟨by omega,ab,by intros; omega⟩

theorem wall_inc {i j : Int} (h : i < j) : wall2 i < wall2 j :=
  Int.add_lt_add (strict h) (strict (by omega))

-- x/d is measured in units of 2^-150.
def leftOf (x d i : Int) : Bool :=
  decide (2*x < wall2 i*d ∨ (2*x = wall2 i*d ∧ i%2 = 0))
def round (x d : Int) := lower (leftOf x d) (-top) top

theorem round_spec (x d : Int) (hd : 0 < d) :
    Valid (round x d) ∧ ∀ i, -top ≤ i → i < top →
      (round x d ≤ i ↔ 2*x < wall2 i*d ∨ (2*x = wall2 i*d ∧ i%2 = 0)) := by
  have mono : ∀ i j, i ≤ j → leftOf x d i → leftOf x d j := by
    intro i j hij hi
    by_cases e : i = j
    · exact e ▸ hi
    have w := Int.mul_lt_mul_of_pos_right (wall_inc (show i < j by omega)) hd
    simp only [leftOf,decide_eq_true_eq] at *
    omega
  obtain ⟨a,b,c⟩ := lower_spec _ mono (-top) top (by decide)
  exact ⟨⟨a,b⟩,fun i l h => by simpa [leftOf,round] using (c i l h).symm⟩

theorem round_mono {x y d : Int} (hd : 0 < d) (xy : x ≤ y) : round x d ≤ round y d := by
  obtain ⟨⟨_,u⟩,f⟩ := round_spec x d hd
  obtain ⟨⟨l,_⟩,g⟩ := round_spec y d hd
  by_cases h : round y d < top
  · have := (g _ l h).mp (Int.le_refl _)
    apply (f _ l h).mpr; omega
  · omega

theorem tie (i : Int) (a : -top ≤ i) (b : i < top) :
    round (wall2 i) 2 = if i%2 = 0 then i else i+1 := by
  obtain ⟨⟨u,v⟩,f⟩ := round_spec (wall2 i) 2 (by decide)
  have m := f i a b
  have l : i ≤ round (wall2 i) 2 := by
    apply Classical.byContradiction; intro h
    have := f (i-1) (by omega) (by omega)
    have := wall_inc (show i-1 < i by omega)
    omega
  have r : round (wall2 i) 2 ≤ i+1 := by
    apply Classical.byContradiction; intro h
    have := f (i+1) (by omega) (by omega)
    have := wall_inc (show i < i+1 by omega)
    omega
  split <;> omega

theorem partition (l h x d : Int) (hd : 0 < d) (lx : l ≤ x) (xh : x ≤ h) :
    ∃ i : Rank, round l d ≤ i.val ∧ i.val ≤ round h d ∧ round x d = i.val ∧
      ∀ j : Rank, round x d = j.val → j = i := by
  exact ⟨⟨_,(round_spec x d hd).1⟩,round_mono hd lx,round_mono hd xh,rfl,
    fun _ hj => Subtype.ext hj.symm⟩
theorem centre_round (i d : Int) (h : Valid i) (hd : 0 < d) : round (q i*d) d = i := by
  obtain ⟨⟨a,b⟩,f⟩ := round_spec (q i*d) d hd
  obtain ⟨u,v⟩ := h
  have l : i ≤ round (q i*d) d := by
    apply Classical.byContradiction; intro e
    have w := (f (i-1) (by omega) (by omega)).mp (by omega)
    have k : wall2 (i-1) < 2*q i := by
      unfold wall2; rw [show i-1+1 = i by omega]; have := strict (show i-1 < i by omega); omega
    have z := Int.mul_lt_mul_of_pos_right k hd
    rw [Int.mul_assoc] at z
    omega
  have r : round (q i*d) d ≤ i := by
    by_cases e : i = top
    · omega
    apply (f i u (by omega)).mpr
    have k : 2*q i < wall2 i := by unfold wall2; have := strict (show i < i+1 by omega); omega
    have z := Int.mul_lt_mul_of_pos_right k hd
    rw [Int.mul_assoc] at z
    exact .inl z
  omega

theorem support (l h d i : Int) (lh : l ≤ h) (hd : 0 < d) :
    (∃ x, l ≤ x ∧ x ≤ h ∧ round x d = i) ↔ round l d ≤ i ∧ i ≤ round h d := by
  constructor
  · rintro ⟨x,u,v,rfl⟩; exact ⟨round_mono hd u,round_mono hd v⟩
  · rintro ⟨a,b⟩
    have u := (round_spec l d hd).1.1
    have v := (round_spec h d hd).1.2
    have c := centre_round i d ⟨by omega,by omega⟩ hd
    by_cases e : q i*d < l
    · have := round_mono hd (show q i*d ≤ l by omega)
      exact ⟨l,by omega,lh,by omega⟩
    by_cases g : h < q i*d
    · have := round_mono hd (show h ≤ q i*d by omega)
      exact ⟨h,lh,by omega,by omega⟩
    exact ⟨_,by omega,by omega,c⟩

theorem rational_mono {x y d e : Int} (hd : 0 < d) (he : 0 < e) (h : x*e ≤ y*d) :
    round x d ≤ round y e := by
  obtain ⟨⟨_,a⟩,f⟩ := round_spec x d hd
  obtain ⟨⟨b,_⟩,g⟩ := round_spec y e he
  by_cases z : round y e < top
  · have r := (g _ b z).mp (Int.le_refl _)
    apply (f _ b z).mpr
    have t := Int.mul_le_mul_of_nonneg_left h (show (0:Int) ≤ 2 by decide)
    by_cases k : 2*x < wall2 (round y e)*d
    · exact .inl k
    have n := Int.mul_le_mul_of_nonneg_right (Int.le_of_not_gt k) (Int.le_of_lt he)
    rw [Int.mul_assoc,Int.mul_assoc,Int.mul_comm d e,← Int.mul_assoc _ e d] at n
    rcases r with r|⟨r,s⟩
    · have m := Int.mul_lt_mul_of_pos_right r hd
      rw [Int.mul_assoc 2] at m
      omega
    · right
      refine ⟨?_,s⟩
      have m := congrArg (fun v => v*d) r
      rw [Int.mul_assoc 2] at m
      apply Classical.byContradiction; intro ne
      have lt := Int.mul_lt_mul_of_pos_right (show wall2 (round y e)*d < 2*x by omega) he
      rw [Int.mul_assoc,Int.mul_assoc,Int.mul_comm d e,← Int.mul_assoc _ e d] at lt
      omega
  · omega
end RN
