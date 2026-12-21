import SliceRun

/-! Evaluate a shared plan using only positions in the first copy.
The letters certify agreement at repeats. They need not be recomputed
on each use. Empty schedules skip their base entirely. -/
namespace Wiring.Phase.Slices
open DAG Guards
variable {R α : Type} [DecidableEq R] {rows : List R} {g : Input}

def factor (s : Schedule) := power 0 (1:Nat) (· + ·) s

theorem factor_bit (s : Schedule) (b : Bool) :
    factor (.bit s b) = b.toNat + (factor s + factor s) := by
  cases b <;> simp [factor,power]

theorem expansion (s : Schedule) (L : List α) :
    expand L s = copies L (factor s) := by
  unfold expand
  induction s with
  | zero => rfl
  | bit v b ih =>
    rw [factor_bit]
    cases b <;> simp only [power,Bool.false_eq_true,↓reduceIte,ih,Bool.toNat_false,
      Bool.toNat_true,Nat.zero_add,copies_add,copies,List.append_nil]

theorem copy_size (n : Nat) (L : List α) : (copies L n).length = n*L.length := by
  induction n with
  | zero => simp [copies]
  | succ n ih => rw [copies,List.length_append,ih,Nat.succ_mul,Nat.add_comm]

theorem zero_power {s : Schedule} (e : factor s = 0) (p : Option (State R)) :
    power none p (chain rows) s = none := by
  induction s with
  | zero => rfl
  | bit v b ih =>
    rw [factor_bit] at e
    have h := ih (by omega)
    cases b
    · rw [power,h]; rfl
    simp at e

def byOffset (rows : List R) (single : Nat → State R) : Nat → Plan α → Nat × Option (State R)
  | _, .empty => (0,none)
  | a, .seam _ => (1,some (single a))
  | a, .join p q =>
    let l := byOffset rows single a p
    let r := byOffset rows single (a+l.1) q
    (l.1+r.1,chain rows l.2 r.2)
  | a, .share p c =>
    let n := factor c
    if n=0 then (0,none)
    else
      let r := byOffset rows single a p
      (n*r.1,power none r.2 (chain rows) c)

theorem offset_correct {n : Nat} (rows : List R) (single : g.Table → State R)
    (fast : Nat → State R) (agree : ∀ j, j < n → fast j = single (g.seam j))
    (p : Plan g.Table) {a m : Nat} (within : a+m ≤ n) (word : p.trace = g.word a m) :
    byOffset rows fast a p = (m,p.run none (fun s => some (single s)) (chain rows)) := by
  induction p generalizing a m with
  | empty =>
    have := congrArg List.length word
    simp [Plan.trace] at this
    subst m; rfl
  | seam s =>
    have := congrArg List.length word
    simp [Plan.trace] at this
    subst m
    simp [Plan.trace,Input.word] at word
    rw [word,byOffset,agree a within]
    rfl
  | join p q l r =>
    rw [Plan.trace] at word
    have z := congrArg List.length word
    rw [List.length_append,Input.word_length] at z
    have e := g.slice a m (i:=0) (j:=p.trace.length) (by omega)
    have f := g.slice a m (i:=p.trace.length) (j:=q.trace.length) (by omega)
    rw [← word,Nat.add_zero,List.drop_zero,List.take_left] at e
    rw [← word,List.drop_left,List.take_length] at f
    simp only [byOffset,l (by omega) e,r (by omega) f,z,Plan.run]
  | share p c ih =>
    rw [Plan.trace,expansion] at word
    have z := congrArg List.length word
    rw [copy_size,Input.word_length] at z
    by_cases b : factor c=0
    · rw [byOffset,ite_eq_left b,Plan.run,zero_power b,← z,b,Nat.zero_mul]
    have le : p.trace.length ≤ m := by rw [← z]; exact Nat.le_mul_of_pos_left _ (by omega)
    have e := g.slice a m (i:=0) (j:=p.trace.length) (by omega)
    rw [← word,Nat.add_zero,List.drop_zero] at e
    obtain ⟨u,d⟩ := Nat.exists_eq_succ_of_ne_zero b
    rw [d,copies,List.take_left] at e
    simp only [byOffset,ite_eq_right b,ih (by omega) e,z,Plan.run]

end Wiring.Phase.Slices
