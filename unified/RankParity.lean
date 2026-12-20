namespace Rank
structure Format where
 p : Nat
 lo : Int
 hi : Int
 prec : 2 ≤ p
 valid : lo ≤ hi
variable (F : Format)
def B : Nat := 2^(F.p-1)
def K := B F * ((F.hi-F.lo).toNat+2)-1
def sig (k : Int) := k.natAbs % B F + if k.natAbs < B F then 0 else B F
def even (k : Int) := sig F k % 2 = 0
theorem block : 2 ∣ B F := by
 unfold B
 rw [show F.p-1=F.p-2+1 by have := F.prec; omega,Nat.pow_succ]
 exact Nat.dvd_mul_left _ _
theorem parity (k : Int) : even F k ↔ k%2=0 := by
 have h := Nat.mod_mod_of_dvd k.natAbs (block F)
 have t := Nat.mod_eq_zero_of_dvd (block F)
 unfold even sig
 split <;> omega
theorem outer : K F % 2 = 1 := by
 have a := Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_right_of_dvd (block F) ((F.hi-F.lo).toNat+2))
 have b : 0 < B F * ((F.hi-F.lo).toNat+2) := Nat.mul_pos (Nat.pow_pos (by decide)) (by omega)
 unfold K; omega
-- Units: one subnormal step; extend one step beyond the finite extremes.
def pos : Nat → Nat
 | 0 => 0
 | i+1 => pos i + 2^(i / B F - 1)
def val (k : Int) : Int := if k<0 then -(pos F k.natAbs : Int) else pos F k.natAbs
theorem odd (k : Int) : val F (-k) = -val F k := by
 by_cases h : k=0
 · simp [h,val,pos]
 simp only [val,Int.natAbs_neg]
 split <;> split <;> omega
theorem inc (k : Int) : val F k < val F (k+1) := by
 have p (i : Nat) : pos F i < pos F (i+1) := by
   rw [pos]; exact Nat.lt_add_of_pos_right (Nat.pow_pos (by decide))
 unfold val
 by_cases h : k<0
 · have e : k.natAbs = (k+1).natAbs+1 := by omega
   have t := p (k+1).natAbs
   rw [← e] at t
   split <;> split <;> first | omega | (have s : (k+1).natAbs = 0 := by omega; rw [s,pos] at *; omega)
 · have t := p k.natAbs
   rw [show k.natAbs+1=(k+1).natAbs by omega] at t
   split <;> split <;> omega
-- x in half-step units with arbitrary positive denominator d.
def wall (d : Nat) (k : Int) := (val F k + val F (k+1))*d
variable {d : Nat}
theorem strict (hd : 0<d) (k : Int) : wall F d (k-1) < wall F d k := by
 unfold wall
 apply Int.mul_lt_mul_of_pos_right _ (by omega)
 have a := inc F (k-1)
 rw [show k-1+1=k by omega] at a ⊢
 have b := inc F k
 omega
def span (d : Nat) (a b x : Int) :=
 (wall F d (a-1)<x ∨ wall F d (a-1)=x ∧ even F a) ∧
 (x<wall F d b ∨ x=wall F d b ∧ even F b)
def cell (d : Nat) (k x : Int) := span F d k k x
theorem ownership (hd : 0<d) (k : Int) :
 (cell F d k (wall F d (k-1)) ↔ k%2=0) ∧ (cell F d k (wall F d k) ↔ k%2=0) := by
 have t := strict F hd k
 simp [cell,span,parity] <;> omega
theorem union (hd : 0<d) (a b x : Int) (h : a≤b) :
 (∃ k, a≤k ∧ k≤b ∧ cell F d k x) ↔ span F d a b x := by
 generalize e : (b-a).toNat = m
 induction m generalizing b with
 | zero =>
   have v : b=a := by omega
   subst b
   constructor
   · rintro ⟨k,l,r,t⟩; rwa [show k=a by omega] at t
   · exact fun t => ⟨a,by omega,by omega,t⟩
 | succ m ih =>
   have t := ih (b-1) (by omega) (by omega)
   have s := strict F hd b
   have splitAt : (∃ k,a≤k ∧ k≤b ∧ cell F d k x) ↔
       (∃ k,a≤k ∧ k≤b-1 ∧ cell F d k x) ∨ cell F d b x := by
     constructor
     · rintro ⟨k,l,r,v⟩
       by_cases y : k=b
       · subst k; exact .inr v
       · exact .inl ⟨k,l,by omega,v⟩
     · rintro (⟨k,l,r,v⟩|v)
       · exact ⟨k,l,by omega,v⟩
       · exact ⟨b,h,by omega,v⟩
   have mon : wall F d a ≤ wall F d (b-1) := by
     clear splitAt t ih
     have eq : a+(m:Int)=b-1 := by omega
     suffices ∀ i : Nat, wall F d a ≤ wall F d (a+i) by
       have q := this m
       rwa [eq] at q
     intro i
     induction i with
     | zero => simp
     | succ i hi =>
       have r := strict F hd (a+↑(i+1:Nat))
       rw [show a+↑(i+1:Nat)-1=a+i by omega] at r
       exact Int.le_trans hi (Int.le_of_lt r)
   rw [splitAt,t]
   have v : wall F d (a-1) < wall F d (b-1) := by
     have r := strict F hd a
     -- strengthen monotonicity by one step
     exact Int.lt_of_lt_of_le r mon
   simp [cell,span,parity] <;> omega
end Rank
namespace Rank
variable (F : Format)
theorem linear (q i : Nat) (h : i ≤ B F) :
 pos F (B F*q+i) = pos F (B F*q)+i*2^(q-1) := by
 induction i with
 | zero => simp
 | succ i ih =>
   have e : (B F*q+i)/B F=q := by
     apply Nat.div_eq_of_lt_le <;> rw [Nat.mul_comm (B F) q]
     · omega
     · rw [Nat.succ_mul]; omega
   rw [← Nat.add_assoc,pos,e,ih (by omega),Nat.succ_mul,Nat.add_assoc]
theorem base (q : Nat) : pos F (B F*(q+1)) = B F*2^q := by
 induction q with
 | zero => simpa [pos] using linear F 0 (B F) (Nat.le_refl _)
 | succ q ih =>
   rw [Nat.mul_succ,linear F _ _ (Nat.le_refl _),ih,Nat.add_sub_cancel,Nat.pow_succ,
     ← Nat.mul_assoc,Nat.mul_two]
theorem encoding (i : Nat) : pos F i = sig F i * 2^(i/B F-1) := by
 have p : 0<B F := Nat.pow_pos (by decide)
 have a := linear F (i/B F) (i%B F) (Nat.le_of_lt (Nat.mod_lt i p))
 rw [Nat.div_add_mod] at a
 simp only [sig,Int.natAbs_natCast]
 rw [a]
 by_cases l : i<B F
 · simp [l,Nat.div_eq_of_lt l,pos]
 · have h : 0<i/B F := (Nat.le_div_iff_mul_le p).mpr (by omega)
   cases e : i/B F with
   | zero => omega
   | succ q => simp [base,l,Nat.add_mul,Nat.add_comm]
theorem extreme : pos F (K F+1) = B F*2^((F.hi-F.lo).toNat+1) := by
 have p : 0 < B F * ((F.hi-F.lo).toNat+2) := Nat.mul_pos (Nat.pow_pos (by decide)) (by omega)
 unfold K
 rw [Nat.sub_add_cancel p,base]
theorem interval (d : Nat) (k x : Int) :
 cell F d k x ↔ if k%2=0 then wall F d (k-1) ≤ x ∧ x ≤ wall F d k
                  else wall F d (k-1) < x ∧ x < wall F d k := by
 simp only [cell,span,parity]; split <;> omega
end Rank
namespace Rank
variable (F : Format)
theorem overflow :
 wall F 1 (K F) = (4*(B F:Int)-1)*2^((F.hi-F.lo).toNat) ∧
 wall F 1 (-(K F:Int)-1) = -wall F 1 (K F) := by
 let r := (F.hi-F.lo).toNat
 have p : 0<B F := Nat.pow_pos (by decide)
 have b : K F = B F*(r+1)+(B F-1) := by
   unfold K; change B F*(r+1+1)-1=_
   rw [Nat.mul_succ]; omega
 have m : pos F (K F) = B F*2^r + (B F-1)*2^r := by
   rw [b,linear F _ _ (by omega),base,Nat.add_sub_cancel]
 have valNat (i : Nat) : val F i = pos F i := by unfold val; rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)),Int.natAbs_natCast]
 constructor
 · unfold wall
   rw [← Int.natCast_succ,valNat,valNat,m,extreme]
   change _ = (4*(B F:Int)-1)*2^r
   change ((↑(B F*2^r+(B F-1)*2^r):Int) + ↑(B F*2^(r+1)))*1 = _
   simp only [Nat.pow_succ,Int.natCast_add,Int.natCast_mul,Int.natCast_sub p,
     Int.natCast_one,Int.natCast_pow,show ((2:Nat):Int)=2 by rfl,Int.sub_mul,Int.one_mul,
     Int.mul_assoc,Int.mul_one,Int.mul_comm ((2:Int)^r) 2,Int.mul_left_comm (B F:Int) 2]
   omega
 · unfold wall
   rw [show -(K F:Int)-1+1= -(K F:Int) by omega,show -(K F:Int)-1= -((K F:Int)+1) by omega,
     odd,odd]
   omega
end Rank
namespace Rank
variable (F : Format) {d : Nat}
def center (d : Nat) (k : Int) := val F k*d
def dist (d : Nat) (x k : Int) := (x-2*center F d k).natAbs
-- Compare also against the two virtual successors at overflow.
def nearest (d : Nat) (x k : Int) :=
 ∀ i : Int, -(K F:Int)-1 ≤ i → i ≤ (K F:Int)+1 → i≠k →
   dist F d x k < dist F d x i ∨ dist F d x k = dist F d x i ∧ even F k
theorem increasing (hd : 0<d) (i j : Int) (h : i<j) : center F d i < center F d j := by
 unfold center
 apply Int.mul_lt_mul_of_pos_right _ (by omega)
 generalize e : (j-i).toNat = n
 induction n generalizing j with
 | zero => omega
 | succ n ih =>
   by_cases l : i=j-1
   · rw [show j=i+1 by omega]; exact inc F i
   · have t := inc F (j-1)
     rw [show j-1+1=j by omega] at t
     exact Int.lt_trans (ih (j-1) (by omega) (by omega)) t
theorem metric (hd : 0<d) (x k : Int) (l : -(K F:Int)≤k) (r : k≤(K F:Int)) :
 nearest F d x k ↔ cell F d k x := by
 have a := increasing F hd (k-1) k (by omega)
 have b := increasing F hd k (k+1) (by omega)
 have w (i : Int) : wall F d i = center F d i + center F d (i+1) := Int.add_mul _ _ _
 simp only [cell,span,w,show k-1+1=k by omega]
 constructor
 · intro h
   have u := h (k-1) (by omega) (by omega) (by omega)
   have v := h (k+1) (by omega) (by omega) (by omega)
   simp only [dist] at u v
   by_cases t : even F k <;> simp [t] at * <;> omega
 · intro h i _ _ ne
   unfold dist
   rcases (show i<k-1 ∨ i=k-1 ∨ i=k+1 ∨ k+1<i by omega) with s|s|s|s
   · have t := increasing F hd i (k-1) s
     left; omega
   · subst i; by_cases t : even F k <;> simp [t] at * <;> omega
   · subst i; by_cases t : even F k <;> simp [t] at * <;> omega
   · have t := increasing F hd (k+1) i s
     left; omega
end Rank
