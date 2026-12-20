import RowsGray
namespace Wiring.Rows

/-- A sufficient precision chosen by the generators. The lower-level
theorems take every admissible user-supplied precision. -/
def precision (r d m : Nat) := r + 10 + ((2*d*m-1).log2+1)
theorem precision_ok (r d m : Nat) :
    r+10 ≤ precision r d m ∧ 128*(2*d*m) ≤ 2^precision r d m ∧
    precision r d m ≤ r + 11 + 2*d*m := by
  have l := Nat.lt_log2_self (n:=2*d*m-1)
  have u := Nat.log2_le_self (2*d*m-1)
  unfold precision
  rw [Nat.pow_add]
  exact ⟨by omega,Nat.mul_le_mul (Nat.pow_le_pow_right (n:=2) (i:=7) (by decide) (by omega))
    (by omega),by omega⟩

structure CNF where
  r : Nat
  m : Nat
  lit : Nat → Nat → Mark
  vars : 0 < r
  nonempty : 0 < m
  bound : ∀ c, c < m → ∀ i, i < 3 → (lit c i).bit < r

namespace CNF
variable (A : CNF)

def serial (b : Nat) (e : b ≤ 2) (p : Nat) (l : A.r+10 ≤ p) (h : 128*(6*A.m) ≤ 2^p) : Spec :=
  ⟨A.r,p,A.m,3,b,fun c i => [A.lit c i],A.vars,A.nonempty,by decide,e,by omega,h,
    fun c a i d t ht => by rw [List.mem_singleton.mp ht]; exact A.bound _ a _ d,
    by simp⟩

def chain (b : Nat) (e : b ≤ 2) := A.serial b e (precision A.r 3 A.m)
  (precision_ok A.r 3 A.m).1 (precision_ok A.r 3 A.m).2.1

/-- prime is the sign of a literal in the serial generator. -/
def holds (v : Bits) (t : Mark) : Bool := v t.bit == t.prime
def clause (c : Nat) (v : Bits) := (List.range 3).any fun i => holds v (A.lit c i)
def sat (v : Bits) := (List.range A.m).all (fun c => A.clause c v)
def K := count A.r A.sat
def failed (v : Bits) := total A.m (fun c => (!A.clause c v).toNat)
def mask (c : Nat) (i : Nat) (b : Bool) :=
  (List.range 3).all fun t => decide ((A.lit c t).bit = i → b ≠ (A.lit c t).prime)
def offset := total A.m (fun c => choices (A.mask c) A.r)

theorem mask_eq {c : Nat} (a : c < A.m) (v : Bits) :
    matchesAll (A.mask c) v A.r = !A.clause c v := by
  apply Bool.eq_iff_iff.mpr
  simp only [matchesAll,mask,List.all_eq_true,List.mem_range,decide_eq_true_eq,
    clause,Bool.not_eq_eq_eq_not,Bool.not_true,List.any_eq_false,holds,beq_iff_eq]
  constructor
  · intro h i b; exact h _ (A.bound c a i b) i b rfl
  intro h i _ j b e; subst i; exact h j b

theorem sat_iff (v : Bits) : A.sat v = true ↔ A.failed v = 0 := by
  simp [sat,failed,total_zero_iff]

theorem mask_offset : weight A.r A.failed = A.offset := by
  unfold offset failed
  rw [← gray_weight,total_swap]
  apply total_ext
  intro c a
  rw [← choices_count,count,← gray_weight]
  apply total_ext
  intro j _
  rw [mask_eq A a]

section
variable {A} {b p : Nat} {e : b ≤ 2} {l : A.r+10 ≤ p} {h : 128*(6*A.m) ≤ 2^p}
theorem block_truth (j c : Nat) :
    broken (A.serial b e p l h) j c = !A.clause c (gray j) := by
  apply Bool.eq_iff_iff.mpr
  simp only [broken,holes,serial,List.all_eq_true,List.mem_range,List.length_map,clause,
    Bool.not_eq_eq_eq_not,Bool.not_true,List.any_eq_false,decide_eq_true_eq]
  have aux (t : Mark) :
      0 < ([t].filter (active (gray j))).length ↔ ¬holds (gray j) t = true := by
    by_cases u : active (gray j) t = true <;> simp [u] <;> simpa [active,holds] using u
  exact forall_congr' (fun i => imp_congr_right fun _ => aux _)

theorem loss_eq (j c : Nat) :
    loss (A.serial b e p l h) j c = total c (fun i => (!A.clause i (gray j)).toNat) := by
  induction c with
  | zero => rfl
  | succ c ih => rw [loss,total_succ,block_truth,ih]

theorem fail_eq (j : Nat) : failures (A.serial b e p l h) j = A.failed (gray j) :=
  loss_eq j A.m

theorem model_eq : models (A.serial b e p l h) = A.K := by
  unfold models K count
  rw [← gray_weight]
  apply total_ext
  intro j _
  rw [fail_eq,show (A.failed (gray j) == 0) = A.sat (gray j) by
    apply Bool.eq_iff_iff.mpr; rw [beq_iff_eq,sat_iff]]

theorem offset_eq : D (A.serial b e p l h) = A.offset := by
  rw [D,← mask_offset,← gray_weight]
  exact total_ext (fun j _ => fail_eq j)

def num (b n d k : Nat) :=
  if b=0 then n+d else if b=1 then 1+d else 2+d+k-(n+(decide (0<k)).toNat)

theorem identity (y : b=2) :
    formulaCount (A.serial b e p l h) + 2^A.r + (decide (0<A.K)).toNat =
    2 + A.offset + A.K := by
  let f := A.serial b e p l h
  have eq : wins f = decide (0<A.K) := by
    apply Bool.eq_iff_iff.mpr; rw [wins_pos,decide_eq_true_eq,show models f = A.K from model_eq]
  have key := (serial_count (f:=f) (by intros; exact Nat.le_refl 1)).2.2 y
  rw [eq,show D f = A.offset from offset_eq,show models f = A.K from model_eq] at key
  exact key

theorem counts : formulaCount (A.serial b e p l h) = num b (2^A.r) A.offset A.K := by
  let f := A.serial b e p l h
  have cl := serial_count (f:=f) (by intros; exact Nat.le_refl 1)
  rcases (show b=0 ∨ b=1 ∨ b=2 by omega) with m|m|m
  · exact (cl.1 m).trans (by rw [show D f = A.offset from offset_eq,num,ite_eq_left m]; rfl)
  · exact (cl.2.1 m).trans (by rw [show D f = A.offset from offset_eq,num,ite_eq_right (by omega),ite_eq_left m])
  rw [num,ite_eq_right (by omega),ite_eq_right (by omega)]
  have := identity (A:=A) (e:=e) (l:=l) (h:=h) m
  omega

end

def dummy (A : CNF) : CNF :=
  ⟨A.r+1,A.m,A.lit,by omega,A.nonempty,
    fun c a i d => Nat.lt_succ_of_lt (A.bound c a i d)⟩

theorem unused (A : CNF) (v : Bits) (t : Bool) {c : Nat} (a : c < A.m) :
    (dummy A).clause c (put A.r t v) = A.clause c v := by
  apply Bool.eq_iff_iff.mpr
  simp only [clause,List.any_eq_true,List.mem_range,dummy,holds]
  apply exists_congr; intro i
  apply and_congr_right; intro b
  simp [put,Nat.ne_of_lt (A.bound c a i b)]

theorem double_models (A : CNF) : (dummy A).K = 2*A.K := by
  have same (v : Bits) (t : Bool) : (dummy A).sat (put A.r t v) = A.sat v := by
    apply Bool.eq_iff_iff.mpr
    simp only [sat,List.all_eq_true,List.mem_range]
    change (∀ c, c < A.m → _) ↔ _
    exact forall_congr' (fun c => imp_congr_right fun b => by rw [unused A v t b])
  change weight (A.r+1) (fun v => ((dummy A).sat v).toNat) = _
  rw [weight_step,Nat.two_mul]
  simp only [same,K,count]

theorem double_offset (A : CNF) : (dummy A).offset = 2*A.offset := by
  have same (v : Bits) (t : Bool) : (dummy A).failed (put A.r t v) = A.failed v := by
    exact total_ext (n:=A.m) (fun c b => by rw [unused A v t b])
  rw [← mask_offset,← mask_offset]
  change weight (A.r+1) (dummy A).failed = _
  rw [weight_step,Nat.two_mul]; simp only [same]

end CNF
end Wiring.Rows
