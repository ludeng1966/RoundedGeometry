import RowsTheorems
open Lean.Grind Std RN Margin
namespace Wiring.Rows
namespace Circuit

/-- Wires 0,...,r-1 are the input. Gate n reads two earlier wires and
writes exactly wire n. The same wire may be read twice. -/
inductive Net (r : Nat) : Nat → Type where
  | inputs : Net r r
  | nand {n : Nat} (prev : Net r n) (x y : Fin n) : Net r (n+1)

variable {r n : Nat}

def output (v : Bits) (x y : Nat) := !(v x && v y)
def eval : {n : Nat} → Net r n → Bits → Bits
  | _,.inputs,v => v
  | n+1,.nand prev x y,v =>
    let w := eval prev v
    put n (output w x y) w

def rule (n x y c i : Nat) : Mark :=
  if c=0 then ⟨if i=0 then x else if i=1 then y else n,false⟩
  else ⟨if i=0 then (if c=1 then x else y) else n,true⟩

structure Table (n : Nat) where
  m : Nat
  lit : Nat → Nat → Mark
  bound : ∀ c, c < m → ∀ i, i < 3 → (lit c i).bit < n

def row (l : Nat → Mark) (v : Bits) :=
  (List.range 3).any (fun i => CNF.holds v (l i))
def checks (T : Table n) (v : Bits) :=
  (List.range T.m).all fun c => row (T.lit c) v
def extend (T : Table n) (x y : Fin n) : Table (n+1) where
  m := T.m + 3
  lit c := if c < T.m then T.lit c else rule n x y (c-T.m)
  bound := by
    intro c _ i a; split
    · rename_i h; exact Nat.lt_succ_of_lt (T.bound c h i a)
    unfold rule; split <;> simp only <;> split <;> try split
    all_goals omega

def table : {n : Nat} → Net r n → Table n
  | _,.inputs => ⟨0,fun _ _ => ⟨0,true⟩,by omega⟩
  | _,.nand prev x y => extend (table prev) x y

theorem table_size (N : Net r n) : (table N).m + 3*r = 3*n := by
  induction N with
  | inputs => simp [table]
  | nand _ _ _ ih => simp only [table,extend]; omega

theorem gate_ok (v : Bits) (n x y : Nat) :
    (∀ c, c < 3 → row (rule n x y c) v = true) ↔ v n = output v x y := by
  have clauses :
      (∀ c, c < 3 → row (rule n x y c) v = true) ↔
      row (rule n x y 0) v = true ∧ row (rule n x y 1) v = true ∧
        row (rule n x y 2) v = true := by
    constructor
    · intro h; exact ⟨h 0 (by decide),h 1 (by decide),h 2 (by decide)⟩
    rintro ⟨a,b,d⟩ c e
    rcases (show c=0 ∨ c=1 ∨ c=2 by omega) with rfl|rfl|rfl <;> assumption
  rw [clauses]
  simp [row,show List.range 3 = [0,1,2] by decide,rule,CNF.holds,output]
  cases vx : v x <;> cases vy : v y <;> cases vn : v n <;> simp

theorem old_row (T : Table n) {c : Nat} (h : c < T.m) (v : Bits) (b : Bool) :
    row (T.lit c) (put n b v) = row (T.lit c) v := by
  apply Bool.eq_iff_iff.mpr
  simp only [row,List.any_eq_true,List.mem_range,CNF.holds]
  apply exists_congr; intro i; apply and_congr_right; intro a
  simp [put,Nat.ne_of_lt (T.bound c h i a)]

theorem extend_ok (T : Table n) (x y : Fin n) (v : Bits) (b : Bool) :
    checks (extend T x y) (put n b v) = (checks T v && (b == output v x y)) := by
  have out : (∀ c, c < 3 → row (rule n x y c) (put n b v) = true) ↔
      b = output v x y := by
    rw [gate_ok]; simp [put,output,Nat.ne_of_lt x.isLt,Nat.ne_of_lt y.isLt]
  apply Bool.eq_iff_iff.mpr
  simp only [checks,extend,List.all_eq_true,List.mem_range,Bool.and_eq_true,beq_iff_eq]
  rw [← out]
  constructor
  · intro h
    refine ⟨fun c a => ?_,fun c a => ?_⟩
    · have := h c (by omega)
      rwa [ite_eq_left a,old_row T a] at this
    have := h (T.m+c) (by omega)
    rwa [ite_eq_right (by omega : ¬ T.m+c<T.m),Nat.add_sub_cancel_left] at this
  rintro ⟨h,g⟩ c a
  split
  · rename_i m; rw [old_row T m]; exact h c m
  exact g _ (by omega)

/-- Parsimony holds for every continuation, including a test on an
internal wire. Only one value of each new bit survives. -/
theorem unique_extension (N : Net r n) (test : Bits → Bool) :
    count n (fun w => checks (table N) w && test w) =
      count r (fun v => test (eval N v)) := by
  induction N generalizing test with
  | inputs => simp [table,checks,eval]
  | @nand n prev x y ih =>
    let post := fun w : Bits => test (put n (output w x y) w)
    rw [show (fun v => test (eval (prev.nand x y) v)) = fun v => post (eval prev v) from rfl,
      ← ih post,count,count,weight_step,← weight_add]
    apply ext_weight; intro v
    simp only [table,extend_ok,post]
    cases output v x y <;> simp

def formula (N : Net r n) (o : Fin n) : CNF where
  r := n
  m := (table N).m+1
  lit c := if c < (table N).m then (table N).lit c else fun _ => ⟨o,true⟩
  vars := Nat.lt_of_le_of_lt (Nat.zero_le _) o.isLt
  nonempty := Nat.zero_lt_succ _
  bound := by
    intro c _ i b; split
    · rename_i h; exact (table N).bound c h i b
    exact o.isLt

def accepted (N : Net r n) (o : Fin n) := count r (fun v => eval N v o)
theorem parsimonious (N : Net r n) (o : Fin n) : (formula N o).K = accepted N o := by
  have eq (v : Bits) : (formula N o).sat v = (checks (table N) v && v o) := by
    apply Bool.eq_iff_iff.mpr
    simp only [CNF.sat,formula,CNF.clause,checks,row,List.all_eq_true,List.mem_range,
      Bool.and_eq_true]
    constructor
    · intro g
      refine ⟨fun c h => ?_,?_⟩
      · simpa only [ite_eq_left h] using g c (by omega)
      have a := g (table N).m (by omega)
      simpa [CNF.holds,show ∃ i : Nat, i < 3 from ⟨0,by decide⟩] using a
    rintro ⟨g,b⟩ c a
    by_cases h : c < (table N).m
    · rw [ite_eq_left h]; exact g c h
    simp [h,CNF.holds,b]; exact ⟨0,by decide⟩
  rw [CNF.K,funext eq]
  exact unique_extension N (fun v => v o)

variable {F : Type} [LE F] [LT F] [IsLinearOrder F] [LawfulOrderLT F] [Field F] [OrderedRing F]
theorem circuit_query (complete : CompleteD F) (N : Net r n) (o : Fin n) (σ : Bool)
    (k : Nat) (a : Answer F (formula N o).query σ k) :
    (formula N o).recover k = accepted N o :=
  ((formula N o).single_query complete a).trans (parsimonious N o)

end Circuit
end Wiring.Rows
