import TapeBasics

/-! Bounded iteration. The first new stack holds the current word.
The second holds the descending counter. After the body is evaluated,
the old word is cleared and the next word replaces it. -/
namespace Uniform
open Counting
variable {X Y Z : Type} {μ : X → Nat} {f g h : X → Nat} {m n k i j : Nat}
variable {E : Env X} {G : Env Y} {F : Env Z} {r : Y → X}
variable {u v w : X → Word} {x : X} {s : Bank}
variable {a b : X → Bool}
variable {state : X → Nat → Word} {cap : X → Nat}

structure Frame (E : Env X) (k : Nat) (f : X → Nat) where
  arg : X
  j : Nat
  store : Bank
  bound : j < f arg
  ready : Ready E k arg store

def record (s : Bank) (k : Nat) (w : Word) (n : Nat) :=
  set (set s k w) (k+1) (unary n)

def loopEnv (E : Env X) (k : Nat) (f : X → Nat) (state : X → Nat → Word) : Env (Frame E k f) :=
  ⟨fun p => E.size p.arg, k+2, fun p =>
    record p.store k (state p.arg p.j) (f p.arg-p.j-1)⟩

theorem inLoop (l : E.top ≤ k) (f : X → Nat) (state : X → Nat → Word) :
    Ext E (loopEnv E k f state) Frame.arg := by
  refine ⟨show E.top ≤ k+2 by omega,fun p i b => ?_,.base _⟩
  simp [loopEnv,record,show i≠k+1 by omega,show i≠k by omega,p.ready.read _ b]

def cycleBody (k : Nat) (c : Code) :=
  pop (k+1) ;; c ;; drain k ;; send (k+2) k (k+3)

theorem record_ok (a : Ready E k x s) (l : E.top ≤ k) (m : j < f x) :
    Ready (loopEnv E k f state) (k+2) ⟨x,j,s,m,a⟩
      (record s k (state x j) (f x-j-1)) := by
  exact ⟨fun _ _ => rfl,((a.write l (state x j)).write (by omega) (unary (f x-j-1))).blank⟩

theorem exchange {xw : Word} (l : s k = xw) (g : s (k+2) = []) (b : s (k+3) = []) (z : Word) :
    Runs (drain k ;; send (k+2) k (k+3)) (set s (k+2) z) (set s k z)
      ((xw.length*2+1)+(z.length*8+2)) := by
  have u := Runs.drain_ok ((off_set s z (show k ≠ k+2 by omega)).trans l)
  have v := Runs.send_ok (by omega : k+2≠k) (by omega : k+2≠k+3) (by omega : k≠k+3)
    (by simp : set (set s (k+2) z) k [] (k+2)=z)
    (at_set ..) (by simp [b] : set (set s (k+2) z) k [] (k+3)=[])
  have t := u.seq v
  rwa [disjoint (set s (k+2) z) _ _ (show k ≠ k+2 by omega),set_set,set_set,
    show set s (k+2) []=s from g ▸ set_self s (k+2),List.append_nil] at t

def tickPrice (t b : Nat) := 1+(t+((b*2+1)+(b*8+2)))+1

theorem iteration {c : Code} {p : Nat → Nat} {t : Nat}
    (hs : Ready E k x s) (l : E.top ≤ k)
    (run : ∀ a r, Ready (loopEnv E k f state) (k+2) a r →
      Runs c r (set r (k+2) (state a.arg (a.j+1))) (p (E.size a.arg)))
    (bound : ∀ j, j≤f x → (state x j).length ≤ t) (e : j+n = f x) :
    Runs (.loop (more (k+1)) (cycleBody k c)) (record s k (state x j) n)
      (set s k (state x (f x))) (n*tickPrice (p (E.size x)) t + 1) := by
  induction n generalizing j with
  | zero =>
    have z : record s k (state x j) 0 = set s k (state x j) := by
      unfold record; rw [unary_zero,disjoint s _ _ (by omega : k ≠ k+1)]
      rw [show set s (k+1) [] = s from hs.blank (k+1) (by omega) ▸ set_self s (k+1)]
    have m : (more (k+1)).on (record s k (state x j) 0) = false := by
      simp [Test.on,more,record]
    have q : j = f x := by omega
    rw [Nat.zero_mul,Nat.zero_add,← q,← z]
    exact .exit m
  | succ n ih =>
    apply Runs.moreTime
    · apply Runs.again (u:=record s k (state x (j+1)) n)
      · simp [Test.on,more,record,unary_succ]
      · have v := run ⟨x,j,s,by omega,hs⟩ _ (record_ok hs l (by omega))
        change Runs c (record s k (state x j) (f x-j-1))
          (set (record s k (state x j) (f x-j-1)) (k+2) (state x (j+1))) (p (E.size x)) at v
        rw [show f x-j-1=n by omega] at v
        have h := Runs.pop_ok (at_set (set s k (state x j)) (k+1) (unary (n+1)))
        rw [set_set,unary_succ,List.tail_cons] at h
        have u := exchange (s:=record s k (state x j) n) (k:=k)
          (by simp [record] : record s k (state x j) n k = state x j)
          (by simp [record,hs.blank (k+2) (by omega)])
          (by simp [record,hs.blank (k+3) (by omega)]) (state x (j+1))
        unfold record at u
        rw [disjoint (set s k (state x j)) _ _ (by omega : k+1 ≠ k),set_set] at u
        rw [← unary_succ] at h
        exact h.seq (v.seq u)
      exact ih (by omega)
    have := bound j (by omega)
    have := bound (j+1) (by omega)
    rw [Nat.succ_mul]; unfold tickPrice
    omega

end Uniform
