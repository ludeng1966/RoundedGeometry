import PhaseLeafData

/-! A structural backstop for every counter used in a shared plan.
With n seams, at most n-1 binary joins can hide new components in
an expanded subtree. The proof does not expand it at run time. -/
namespace Wiring.Phase.Slices.Stack
open DAG Meter
variable {R α : Type} [DecidableEq R] {rows : List R} {v w n m N j k : Nat}
variable {p q : Value R}

def Fits (v n : Nat) : Value R → Prop
  | none => n=0
  | some s => 0<n ∧ Meter.Bridge v s ∧ s.closed+v ≤ n*v

def Limit (v N w : Nat) := N < 2^w ∧ v < 2^w ∧ N*v < 2^w

def checkedMerge (rows : List R) (w : Nat) (a b : State R) : Timed R :=
  let T := splice a b
  let U := close (hubs rows) T
  let Z := hide rows U.1
  let J := select U.1 Z
  let h := (hubs rows).length+1
  let l := (ports rows).length+1
  let work := 1+T.length+U.2+(h+h*l+l*l)*(U.1.length+1)+J.2+2
  let x := Serial.plus w a.closed b.closed 0
  let y := Serial.plus w x.1 J.1.length 0
  (some ⟨keep rows U.1,y.1⟩,work+x.2+y.2)

def join (rows : List R) (w : Nat) : Value R → Value R → Timed R
  | none,x => (x,1)
  | x,none => (x,1)
  | some a,some b =>
    let z := checkedMerge rows w a b
    (z.1,z.2+1)

def joinMax (v w : Nat) := mergeMax v+2*w+3

theorem join_ok (sz : fields rows v) (lim : Limit v N w) (enough : n+m ≤ N)
    (a : Fits v n p) (b : Fits v m q) :
    let z := join rows w p q
    z.1 = chain rows p q ∧ Fits v (n+m) z.1 ∧ z.2 ≤ joinMax v w := by
  cases p with
  | none =>
    change n=0 at a
    subst n
    simp only [join,chain,Nat.zero_add,joinMax]
    exact ⟨trivial,b,by omega⟩
  | some x =>
    cases q with
    | none =>
      change m=0 at b
      subst m
      simp only [join,chain,Nat.add_zero,joinMax]
      exact ⟨trivial,a,by omega⟩
    | some y =>
      let U := close (hubs rows) (splice x y)
      let L := (select U.1 (hide rows U.1)).1.length
      have u : L ≤ v := by
        unfold L
        rw [select_exact]
        exact Nat.le_trans (leaders_size ..) (Nat.le_trans (List.length_filter_le ..)
          (Nat.le_trans (List.length_filter_le ..) sz.2))
      have t := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right v enough) lim.2.2
      rw [Nat.add_mul] at t
      obtain ⟨i,h,c⟩ := a
      obtain ⟨r,g,d⟩ := b
      have z := merge_bound sz h g
      have f : x.closed < 2^w := by omega
      have k : y.closed < 2^w := by omega
      have p1 := Serial.plus_ok f k (Nat.zero_le 1)
      have p2 := Serial.plus_ok (show x.closed+y.closed < 2^w by omega)
        (Nat.lt_of_le_of_lt u lim.2.1) (Nat.zero_le 1)
      have e : checkedMerge rows w x y = (some (mergeClock rows x y).1,
          (mergeClock rows x y).2+(w+1)+(w+1)) := by
        simp only [checkedMerge,mergeClock,p1,Nat.add_zero]
        unfold L U at p2
        simp only [p2,Nat.add_zero]
      simp only [join,e,chain,joinMax]
      refine ⟨by rw [merge_exact],⟨by omega,z.1,?_⟩,by omega⟩
      change x.closed+y.closed+L+v ≤ (n+m)*v
      rw [Nat.add_mul];omega

end Wiring.Phase.Slices.Stack
