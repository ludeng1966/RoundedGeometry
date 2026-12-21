import PhasePower

/-! End-to-end traversal by offset. The offset, accumulated length
and both counter additions are binary. A zero replication never
evaluates its operand. Other operands are evaluated once. -/
namespace Wiring.Phase.Slices.Stack
open DAG Meter
variable {R α : Type} [DecidableEq R] {rows : List R} {v w n m N j k : Nat}
variable {p q : Value R}
variable {f : Nat → Packet R} {leaf : Nat → State R} {b : Nat}

def tour (rows : List R) (w : Nat) (f : Nat → Packet R) : Nat → Plan α → Packet R
  | _, .empty => ⟨0,none,1⟩
  | j, .seam _ => f j
  | j, .join p q =>
    let a := tour rows w f j p
    let i := Serial.plus w j a.len 0
    let b := tour rows w f i.1 q
    let z := combine rows w a b
    ⟨z.len,z.val,a.cells+b.cells+z.cells+i.2+1⟩
  | j, .share p s =>
    if nonzero s then
      let a := tour rows w f j p
      let z := times rows w a s
      ⟨z.len,z.val,a.cells+z.cells+rounds s+1⟩
    else ⟨0,none,rounds s+1⟩

def price (v w b : Nat) := b + pairMax v w + w + timesMax v w + 8

theorem by_len (rows : List R) (leaf : Nat → State R) (j : Nat) (P : Plan α) :
    (byOffset rows leaf j P).1 = P.trace.length := by
  induction P generalizing j with
  | empty => rfl
  | seam => rfl
  | join _ _ l r => simp only [byOffset,Plan.trace,List.length_append,l,r]
  | share _ s ih =>
    rw [byOffset,Plan.trace,expansion,copy_size]
    dsimp only
    split
    · simp [*]
    simp only [ih]

theorem tour_ok (sz : fields rows v) (lim : Limit v N w)
    (base : ∀ j, j < N → (f j).sound v 1 (some (leaf j)) b)
    (P : Plan α) (valid : j + P.trace.length ≤ N) :
    (tour rows w f j P).sound v P.trace.length
      (byOffset rows leaf j P).2 (1+P.cost*price v w b) := by
  induction P generalizing j with
  | empty => simp [tour,Packet.sound,byOffset,Plan.trace,Fits,Plan.cost]
  | seam =>
    change j+1 ≤ N at valid
    have t := base j valid
    refine ⟨t.1,t.2.1,t.2.2.1,?_⟩
    have := t.2.2.2
    rw [tour,Plan.cost,Nat.one_mul,price]; omega
  | join p q l r =>
    rw [Plan.trace,List.length_append] at valid ⊢
    have a := l (j:=j) (by omega)
    have d := r (j:=j+p.trace.length) (by omega)
    have e := combine_ok sz lim (by omega) a d
    have h := lim.1
    have m := Serial.plus_ok (show j < 2^w by omega) (show p.trace.length < 2^w by omega)
      (Nat.zero_le 1)
    simp only [tour,a.1,m,Nat.add_zero,byOffset,by_len]
    refine ⟨e.1,e.2.1,e.2.2.1,?_⟩
    have := a.2.2.2; have := d.2.2.2; have := e.2.2.2
    rw [Plan.cost,Nat.succ_mul,Nat.add_mul]
    dsimp only
    unfold price at *
    omega
  | share p s ih =>
    rw [Plan.trace,expansion,copy_size] at valid ⊢
    by_cases z : factor s=0
    · have u : nonzero s = false := Bool.eq_false_iff.mpr (by intro g; have := (nonzero_iff s).mp g; omega)
      have h := Nat.le_mul_of_pos_right (rounds s) (show 0 < price v w b by unfold price; omega)
      simp only [tour,u,Bool.false_eq_true,↓reduceIte,Packet.sound,byOffset,z,Nat.zero_mul,
        Fits,Plan.cost,Nat.add_mul]
      simp only [true_and]
      omega
    have k := Nat.le_mul_of_pos_left p.trace.length (show 0 < factor s by omega)
    have a := ih (j:=j) (by omega)
    have d := times_ok sz lim a s (by omega)
    have h := (nonzero_iff s).mpr (by omega)
    simp only [tour,h,↓reduceIte,byOffset,z]
    refine ⟨d.1,d.2.1,d.2.2.1,?_⟩
    have r : 0<rounds s := by
      cases s with
      | zero => contradiction
      | bit => rw [rounds];omega
    have g := Nat.mul_le_mul_left (rounds s) (show timesMax v w+3 ≤ price v w b by unfold price;omega)
    rw [Nat.mul_add] at g
    have := a.2.2.2; have := d.2.2.2
    rw [Plan.cost,Nat.add_mul]
    dsimp only
    omega

def finalize (rows : List R) (w : Nat) (x : Value R) :=
  let p := x.getD ⟨[],0⟩
  let A := active (ports rows) p.links
  let J := select p.links A
  let z := Serial.plus w p.closed J.1.length 0
  ((z.1,finalReach p),J.2+((ports rows).length+2)*(p.links.length+1)+1+z.2)

def finalizeMax (v w : Nat) := exitMax v+(w+1)

theorem finalize_ok (sz : fields rows v) (lim : Limit v N w) (h : Fits v N p) :
    let a := p.getD ⟨[],0⟩
    (finalize rows w p).1 = (finalCount rows a,finalReach a) ∧ (finalize rows w p).2 ≤ finalizeMax v w := by
  let a := p.getD ⟨[],0⟩
  have u : Meter.Bridge v a ∧ a.closed < 2^w := by
    have := lim.2.2
    unfold a
    cases p with
    | none => exact ⟨Nat.zero_le _,Nat.pow_pos (by decide)⟩
    | some s =>
      obtain ⟨_,k,t⟩ := h
      exact ⟨k,show s.closed < 2^w by omega⟩
  have b : (select a.links (active (ports rows) a.links)).1.length ≤ v := by
    rw [select_exact]
    exact Nat.le_trans (leaders_size ..) (Nat.le_trans (List.length_filter_le ..) sz.1)
  have m := Serial.plus_ok u.2 (Nat.lt_of_le_of_lt b lim.2.1) (Nat.zero_le 1)
  have e : finalize rows w p = ((exitClock rows a).1,(exitClock rows a).2+(w+1)) := by
    unfold a at *
    simp only [finalize,exitClock,m,Nat.add_zero]
  rw [e,exit_exact]
  exact ⟨rfl,Nat.add_le_add_right (exit_bound sz u.1) _⟩

end Wiring.Phase.Slices.Stack
