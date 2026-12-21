import PhaseMerge

/-! The counter is external to the state. A shared operand is
evaluated once, and each doubling charges one join. -/
namespace Wiring.Phase.Slices.Meter
open DAG
variable {R α : Type} [DecidableEq R] {rows : List R} {v : Nat}

abbrev Value (R : Type) := Option (State R)
abbrev Timed (R : Type) := Value R × Nat
def small (v : Nat) : Value R → Prop
  | none => True
  | some s => Bridge v s

def connect (rows : List R) : Value R → Value R → Timed R
  | none,x => (x,1)
  | x,none => (x,1)
  | some a,some b =>
    let m := mergeClock rows a b
    (some m.1,1+m.2)

theorem connect_exact (rows : List R) (a b : Value R) :
    (connect rows a b).1 = chain rows a b := by
  cases a <;> cases b <;> simp [connect,chain,merge_exact]

def perNode (v : Nat) := baseMax v + mergeMax v + 1

theorem connect_bound (size : fields rows v) {a b : Value R} (l : small v a) (r : small v b) :
    small v (connect rows a b).1 ∧ (connect rows a b).2 ≤ perNode v := by
  cases a <;> cases b <;> simp only [connect,perNode]
  · exact ⟨r,by omega⟩
  · exact ⟨r,by omega⟩
  · exact ⟨l,by omega⟩
  have h := merge_bound size l r
  exact ⟨h.1,by omega⟩

def double (rows : List R) (a : Value R) : Schedule → Timed R
  | .zero => (none,0)
  | .bit s b =>
    let x := double rows a s
    let y := connect rows x.1 x.1
    if b then
      let z := connect rows a y.1
      (z.1,x.2+y.2+z.2)
    else (y.1,x.2+y.2)

theorem double_exact (rows : List R) (a : Value R) (s : Schedule) :
    (double rows a s).1 = power none a (chain rows) s := by
  induction s with
  | zero => rfl
  | bit t b ih =>
    cases b <;> simp [double,power,connect_exact,ih]

theorem double_bound (size : fields rows v) {a : Value R} (h : small v a) (s : Schedule) :
    small v (double rows a s).1 ∧ (double rows a s).2 ≤ rounds s * perNode v := by
  induction s with
  | zero => exact ⟨trivial,by simp [double,rounds]⟩
  | bit t b ih =>
    have u := connect_bound size ih.1 ih.1
    have w := connect_bound size h u.1
    cases b <;> simp only [double,rounds,Bool.toNat_false,Bool.toNat_true,Nat.add_zero,
      Nat.succ_mul,↓reduceIte,Bool.false_eq_true]
    · exact ⟨u.1,by omega⟩
    exact ⟨w.1,by omega⟩

def run (rows : List R) (test : α → Port R → Port R → Bool) : Plan α → Timed R
  | .empty => (none,0)
  | .seam t =>
    let z := baseClock rows (test t)
    (some z.1,z.2)
  | .join a b =>
    let x := run rows test a
    let y := run rows test b
    let z := connect rows x.1 y.1
    (z.1,x.2+y.2+z.2)
  | .share a s =>
    let x := run rows test a
    let z := double rows x.1 s
    (z.1,x.2+z.2)

theorem run_exact (rows : List R) (test : α → Port R → Port R → Bool) (P : Plan α) :
    (run rows test P).1 = P.run none (fun t => some (base rows (test t))) (chain rows) := by
  induction P <;> simp_all only [run,Plan.run,base_exact,connect_exact,double_exact]

theorem run_bound (size : fields rows v) (test : α → Port R → Port R → Bool) (P : Plan α) :
    small v (run rows test P).1 ∧ (run rows test P).2 ≤ P.cost * perNode v := by
  induction P with
  | empty => exact ⟨trivial,by simp [run,Plan.cost]⟩
  | seam t =>
    have z := base_bound size (test t)
    refine ⟨z.1,?_⟩
    rw [Plan.cost,Nat.one_mul,perNode]
    exact Nat.le_trans z.2 (by omega)
  | join a b l r =>
    have h := connect_bound size l.1 r.1
    simp only [run,Plan.cost,Nat.succ_mul,Nat.add_mul]
    exact ⟨h.1,Nat.add_le_add (Nat.add_le_add l.2 r.2) h.2⟩
  | share a s ih =>
    have z := double_bound size ih.1 s
    rw [Plan.cost,Nat.add_mul]
    exact ⟨z.1,Nat.add_le_add ih.2 z.2⟩

def finish (rows : List R) (test : α → Port R → Port R → Bool) (P : Plan α) :=
  let r := run rows test P
  let z := exitClock rows (r.1.getD ⟨[],0⟩)
  (z.1,r.2+z.2)

theorem finish_bound (size : fields rows v) (test : α → Port R → Port R → Bool) (P : Plan α) :
    (finish rows test P).2 ≤ P.cost * perNode v + exitMax v := by
  obtain ⟨h,w⟩ := run_bound size test P
  have u : Bridge v ((run rows test P).1.getD ⟨[],0⟩) := by
    cases e : (run rows test P).1 <;> rw [e] at h
    · exact Nat.zero_le _
    exact h
  exact Nat.add_le_add w (exit_bound size u)

end Wiring.Phase.Slices.Meter
