import SerialCost

/-! Sign-magnitude registers, including comparisons at equality and
floor division by a positive register for negative grid coordinates. -/
namespace Serial
variable {x y : Int} {w d : Nat}

def signed (neg : Bool) (n : Nat) : Int := if neg then -(n : Int) else n
def sign (x : Int) := decide (x<0)
def evenFlag (x : Int) := decide (x.natAbs%2=0)

theorem low_bit (x : Int) : evenFlag x = decide (x%2=0) := by
  simp [evenFlag,Int.natAbs_emod_two]

def before (w : Nat) (x y : Int) : Bool × Nat :=
  if sign x = sign y then
    let z := if sign x then minus w y.natAbs x.natAbs 0 else minus w x.natAbs y.natAbs 0
    (decide (z.1.2 ≠ 0),z.2+1)
  else (sign x,1)

theorem before_ok (a : x.natAbs < 2^w) (b : y.natAbs < 2^w) :
    (before w x y).1 = decide (x<y) ∧ (before w x y).2 ≤ w+2 := by
  have i := borrow a b
  have j := borrow b a
  simp only [before,sign,decide_eq_decide,decide_eq_true_eq]
  repeat' first | split | (simp only [decide_eq_decide]; omega)

def add (w : Nat) (x y : Int) : Int × Nat :=
  if sign x = sign y then
    let z := plus w x.natAbs y.natAbs 0
    (signed (sign x) z.1,z.2+1)
  else
    let z := minus w x.natAbs y.natAbs 0
    if z.1.2=0 then (signed (sign x) z.1.1,z.2+1) else
      let t := minus w y.natAbs x.natAbs 0
      (signed (sign y) t.1.1,z.2+t.2+1)

theorem add_ok (a : x.natAbs < 2^w) (b : y.natAbs < 2^w) :
    (add w x y).1 = x+y ∧ (add w x y).2 ≤ 2*w+3 := by
  have i := borrow a b
  have j := borrow b a
  simp only [add,signed,sign,decide_eq_decide,decide_eq_true_eq,plus_ok a b (Nat.zero_le 1)]
  repeat' first | omega | split

def multiply (w : Nat) (x y : Int) : Int × Nat :=
  let z := times w x.natAbs w y.natAbs
  (signed (sign x != sign y) z.1,z.2+1)

theorem multiply_ok (a : x.natAbs < 2^w) (b : y.natAbs < 2^w) :
    (multiply w x y).1 = x*y ∧ (multiply w x y).2 ≤ quantum w + 1 := by
  refine ⟨?_,Nat.add_le_add_right (costs a b).2.2.1 _⟩
  simp only [multiply,signed,sign,times_ok a b (Nat.le_refl _),Int.natCast_mul]
  have u : (x.natAbs:Int)=if x<0 then -x else x := by split <;> omega
  have v : (y.natAbs:Int)=if y<0 then -y else y := by split <;> omega
  rw [u,v]
  by_cases p : x<0 <;> by_cases q : y<0 <;> simp [p,q,Int.neg_mul,Int.mul_neg]

def floorBy (w : Nat) (x : Int) (d : Nat) : Int × Nat :=
  let z := divide w d w x.natAbs
  if sign x then
    let u := minus w 0 z.1.2 0
    let r := plus w z.1.1 0 (if u.1.2=0 then 0 else 1)
    (-(r.1:Int),z.2+u.2+r.2+1)
  else ((z.1.1:Int),z.2+1)

theorem floor_ok (a : x.natAbs < 2^w) (b : d < 2^w) (h : 0 < d) :
    (floorBy w x d).1 = x / (d:Int) ∧
    (floorBy w x d).2 ≤ quantum w + 2*w+3 := by
  have q := (costs a b).2.2.2 h
  have c := Nat.lt_of_le_of_lt (Nat.div_le_self x.natAbs d) a
  have m := Nat.mod_lt x.natAbs h
  have y : 0<2^w := by omega
  obtain ⟨f,_,g⟩ := borrow y (Nat.lt_trans m b)
  rw [floorBy,divide_ok a h b] at *
  dsimp only at *
  rw [g,plus_ok c y (by split <;> omega)]
  let k := x.natAbs/d
  let r := x.natAbs%d
  have u : (r:Int)+(d:Int)*(k:Int) = (x.natAbs:Int) := by
    rw [← Int.natCast_mul,← Int.natCast_add,Nat.mod_add_div]
  have t : 0 < (d:Int) := by omega
  simp only [sign,decide_eq_true_eq]
  split
  · rename_i l
    split
    · rename_i e
      have h0 : r=0 := Nat.eq_zero_of_le_zero (f.mp e)
      refine ⟨?_,by omega⟩
      symm
      apply ((Int.ediv_emod_unique (a:=x) (b:=d) (r:=0) t).mpr ?_).1
      change (0:Int)+(d:Int)*(-((k+0+0:Nat):Int))=x ∧ _
      rw [Nat.add_zero,Int.mul_neg]; omega
    rename_i e
    have h1 : 0<r := Nat.lt_of_not_le (mt f.mpr e)
    refine ⟨?_,by omega⟩
    symm
    apply ((Int.ediv_emod_unique (a:=x) (b:=d) (r:=(d:Int)-r) t).mpr ?_).1
    change (d:Int)-r+(d:Int)*(-((k+0+1:Nat):Int))=x ∧ _
    simp only [Int.natCast_add,Int.natCast_zero,Int.add_zero,Int.natCast_one,
      Int.mul_neg,Int.mul_add,Int.mul_one]
    unfold r k at *
    omega
  refine ⟨?_,by omega⟩
  symm
  apply ((Int.ediv_emod_unique (a:=x) (b:=d) (r:=r) t).mpr ?_).1
  dsimp only
  unfold r k at *
  omega

end Serial
