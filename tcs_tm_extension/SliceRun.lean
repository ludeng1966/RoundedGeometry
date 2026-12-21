import SliceJoin
import GuardStream

/-! A trace can occur in many positions in the true input. The
invariant quantifies over all these positions. This handles sharing
without assuming a concatenation law on malformed seam words. -/
namespace Wiring.Phase.Slices
open Wiring.Summary
variable {R A B D : Type} {i j k : Nat}
open Guards DAG
variable [DecidableEq R] {g : Input} {G : Net R} {rows : List R} {n : Nat}

def chain (rows : List R) : Option (State R) → Option (State R) → Option (State R)
  | none, q => q
  | p, none => p
  | some p, some q => some (glue rows p q)

def stands (g : Input) (G : Net R) (n : Nat) (L : List g.Table) (p : Option (State R)) :=
  ∀ a m, a+m ≤ n → L = g.word a m →
    match p with
    | none => m = 0
    | some t => Valid G a (a+m) t

omit [DecidableEq R] in
theorem stands_empty (g : Input) (G : Net R) (n : Nat) : stands g G n [] none := by
  intro a m _ h
  have := congrArg List.length h
  simp only [List.length_nil,Input.word_length] at this
  exact this.symm

theorem stands_join (all : Full rows) {L U : List g.Table} {p q : Option (State R)}
    (l : stands g G n L p) (r : stands g G n U q) :
    stands g G n (L++U) (chain rows p q) := by
  intro a m le h
  have z := congrArg List.length h
  rw [List.length_append,Input.word_length] at z
  have e := g.slice a m (i:=0) (j:=L.length) (by omega)
  have f := g.slice a m (i:=L.length) (j:=U.length) (by omega)
  rw [← h,Nat.add_zero,List.drop_zero,List.take_left] at e
  rw [← h,List.drop_left,List.take_length] at f
  have w := l a L.length (by omega) e
  have u := r (a+L.length) U.length (by omega) f
  cases p <;> cases q <;> simp only [chain] at *
  · omega
  · simpa only [← z,w,Nat.add_zero,Nat.zero_add] using u
  · rwa [show a+m=a+L.length by omega]
  rw [show a+m=a+L.length+U.length by omega]
  exact w.glue_ok all u

theorem stands_power (all : Full rows) {L : List g.Table} {p : Option (State R)}
    (h : stands g G n L p) (s : Schedule) :
    stands g G n (expand L s) (power none p (chain rows) s) := by
  unfold expand
  induction s with
  | zero => exact stands_empty _ _ _
  | bit u b ih =>
    cases b
    · exact stands_join all ih ih
    exact stands_join all h (stands_join all ih ih)

theorem stands_plan (all : Full rows) (single : g.Table → State R)
    (baseSpec : ∀ j, j < n → Valid G j (j+1) (single (g.seam j))) (P : Plan g.Table) :
    stands g G n P.trace (P.run none (fun s => some (single s)) (chain rows)) := by
  induction P with
  | empty => exact stands_empty _ _ _
  | seam s =>
    intro a m h e
    have b := congrArg List.length e
    simp only [Plan.trace,List.length_cons,List.length_nil,Input.word_length] at b
    subst m
    simp [Plan.trace,Input.word] at e
    rw [e]; exact baseSpec a h
  | join _ _ l r => exact stands_join all l r
  | share _ t ih => exact stands_power all ih t

def evaluate (rows : List R) (single : g.Table → State R) (P : Plan g.Table) :=
  (P.run none (fun s => some (single s)) (chain rows)).getD ⟨[],0⟩

theorem evaluate_ok (all : Full rows) (single : g.Table → State R)
    (baseSpec : ∀ j, j < n → Valid G j (j+1) (single (g.seam j)))
    (P : Plan g.Table) (word : P.trace = g.word 0 n) (pos : 0 < n) :
    Valid G 0 n (evaluate rows single P) := by
  have h := stands_plan all single baseSpec P 0 n (by omega) word
  rw [Nat.zero_add] at h
  unfold evaluate
  cases e : P.run none (fun s => some (single s)) (chain rows) <;> rw [e] at h
  · exact False.elim ((Nat.ne_of_gt pos) h)
  exact h

end Wiring.Phase.Slices
