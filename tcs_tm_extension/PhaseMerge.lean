import PhaseFlood

/-! Boundary work in full-list scans. The broadest alphabet consists
of three row lists and two pins. An ordinary boundary fits into the
same bound. None of these bounds refers to the number of slices. -/
namespace Wiring.Phase.Slices.Meter
open RN.Flood
variable {X R : Type} [DecidableEq X] [DecidableEq R]
variable {rows : List R} {a b : State R} {v : Nat}

def select (T : List (X × X)) : List X → List X × Nat
  | [] => ([],1)
  | x::L =>
    let q := select T L
    let seen := q.1.any fun y => decide ((x,y) ∈ T)
    (if seen then q.1 else x::q.1,q.2+1+(q.1.length+1)*(T.length+1))

theorem select_exact (T : List (X × X)) (L : List X) : (select T L).1 = leaders T L := by
  induction L <;> simp_all [select,leaders]

def countMax (v t : Nat) := 1+v*(1+(v+1)*(t+1))

theorem select_bound {L : List X} {T : List (X × X)} {t : Nat}
    (lv : L.length ≤ v) (lt : T.length ≤ t) :
    (select T L).2 ≤ countMax v t := by
  have aux (Q : List X) (l : Q.length ≤ v) :
      (select T Q).2 ≤ 1+Q.length*(1+(v+1)*(t+1)) := by
    induction Q with
    | nil => simp [select]
    | cons x q ih =>
      rw [List.length_cons] at l
      have g := ih (by omega)
      have b : (select T q).1.length ≤ q.length := by
        rw [select_exact]; exact leaders_size _ _
      have r := Nat.mul_le_mul (Nat.succ_le_succ (Nat.le_trans b (show q.length ≤ v by omega)))
        (Nat.succ_le_succ lt)
      change ((select T q).1.length+1)*(T.length+1) ≤ (v+1)*(t+1) at r
      simp only [select,List.length_cons,Nat.succ_mul q.length]
      omega
  exact Nat.le_trans (aux L lv) (Nat.add_le_add_left (Nat.mul_le_mul_right _ lv) _)

def Bridge (v : Nat) (p : State R) := p.links.length ≤ v*v

def fields (rows : List R) (v : Nat) :=
  (ports rows).length ≤ v ∧ (hubs rows).length ≤ v

omit [DecidableEq R] in
theorem fields_size (h : 3*rows.length+2 ≤ v) : fields rows v := by
  rw [fields,ports_size,hubs_size]; omega

def baseClock (rows : List R) (f : Port R → Port R → Bool) : State R × Nat :=
  let P := ports rows
  let C := close P (table P f)
  (⟨C.1,0⟩,(P.length+1)*(P.length+1)+C.2)

theorem base_exact (rows : List R) (f : Port R → Port R → Bool) :
    (baseClock rows f).1 = base rows f := by simp [baseClock,base,close_exact]

def baseMax (v : Nat) := (v+1)*(v+1)+closeMax v (v*v)

theorem base_bound (size : fields rows v) (f : Port R → Port R → Bool) :
    Bridge v (baseClock rows f).1 ∧ (baseClock rows f).2 ≤ baseMax v := by
  have h := Nat.mul_le_mul size.1 size.1
  constructor
  · rw [base_exact]
    exact Nat.le_trans (saturate_size _ _) h
  exact Nat.add_le_add (Nat.mul_le_mul (Nat.succ_le_succ size.1) (Nat.succ_le_succ size.1))
    (close_bound size.1 (Nat.le_trans (table_size ..) h))

def mergeClock (rows : List R) (a b : State R) : State R × Nat :=
  let T := splice a b
  let U := close (hubs rows) T
  let Z := hide rows U.1
  let J := select U.1 Z
  let h := (hubs rows).length+1
  let p := (ports rows).length+1
  let work := 1+T.length + U.2 + (h+h*p+p*p)*(U.1.length+1) + J.2 + 2
  (⟨keep rows U.1,a.closed+b.closed+J.1.length⟩,work)

theorem merge_exact (rows : List R) (a b : State R) :
    (mergeClock rows a b).1 = glue rows a b := by
  simp only [mergeClock,close_exact,select_exact,glue,joined,measure]

def mergeMax (v : Nat) :=
  let m := v+1
  1+(v*v+v*v)+closeMax v (v*v+v*v)+(m+m*m+m*m)*(v*v+1)+countMax v (v*v)+2

theorem merge_bound (size : fields rows v) (x : Bridge v a) (y : Bridge v b) :
    Bridge v (mergeClock rows a b).1 ∧ (mergeClock rows a b).2 ≤ mergeMax v := by
  constructor
  · rw [merge_exact]
    exact Nat.le_trans (table_size ..) (Nat.mul_le_mul size.1 size.1)
  have t : (splice a b).length ≤ v*v+v*v := by
    simp only [splice,rename,List.length_append,List.length_map]
    exact Nat.add_le_add x y
  let U := close (hubs rows) (splice a b)
  have c : U.2 ≤ closeMax v (v*v+v*v) := close_bound size.2 t
  have u : U.1.length ≤ v*v := by
    unfold U; rw [close_exact]
    exact Nat.le_trans (saturate_size _ _) (Nat.mul_le_mul size.2 size.2)
  have z : (hide rows U.1).length ≤ v :=
    Nat.le_trans (List.length_filter_le ..)
      (Nat.le_trans (List.length_filter_le ..) size.2)
  have h := Nat.succ_le_succ size.2
  have p := Nat.succ_le_succ size.1
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add_left t _) c)
    (Nat.mul_le_mul (Nat.add_le_add (Nat.add_le_add h (Nat.mul_le_mul h p))
      (Nat.mul_le_mul p p)) (Nat.succ_le_succ u))) (select_bound z u)) _

def exitClock (rows : List R) (p : State R) : (Nat × Bool) × Nat :=
  let A := active (ports rows) p.links
  let J := select p.links A
  ((p.closed+J.1.length,finalReach p),
    J.2+((ports rows).length+2)*(p.links.length+1)+1)

theorem exit_exact (rows : List R) (p : State R) :
    (exitClock rows p).1 = (finalCount rows p,finalReach p) := by
  simp only [exitClock,select_exact,finalCount,measure]

def exitMax (v : Nat) := countMax v (v*v)+(v+2)*(v*v+1)+1

theorem exit_bound (size : fields rows v) (x : Bridge v a) :
    (exitClock rows a).2 ≤ exitMax v :=
  Nat.add_le_add_right (Nat.add_le_add
    (select_bound (Nat.le_trans (List.length_filter_le ..) size.1) x)
    (Nat.mul_le_mul (Nat.add_le_add_right size.1 2) (Nat.succ_le_succ x))) _

end Wiring.Phase.Slices.Meter
