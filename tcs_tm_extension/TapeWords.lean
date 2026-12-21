import TapeLoop

/-! Word length and concatenation. The indexed loop exposes both
the current word and the increasing index, in unary. -/
namespace Uniform
open Counting
variable {X Y Z : Type} {μ : X → Nat} {f g h : X → Nat} {m n k i j : Nat}
variable {E : Env X} {G : Env Y} {F : Env Z} {r : Y → X}
variable {u v w : X → Word} {x : X} {s : Bank}
variable {a b : X → Bool}
variable {state : X → Nat → Word} {cap : X → Nat}

def measure (i j : Nat) := Code.loop (more i) (pop i ;; push j true)

theorem measure_ok {xw : Word} (l : i≠j) (h : s i=xw) (g : s j = unary n) :
    Runs (measure i j) s (set (set s i []) j (unary (n+xw.length))) (xw.length*3+1) := by
  induction xw generalizing s n with
  | nil =>
    rw [show set s i []=s from h ▸ set_self s i,List.length_nil,Nat.add_zero,← g,set_self]
    exact .exit (by simp [Test.on,more,h])
  | cons b xs ih =>
    have a := Runs.seq (Runs.pop_ok h) (Runs.push_ok ((off_set s xs (Ne.symm l)).trans g) true)
    rw [← unary_succ] at a
    have e := ih ((off_set (set s i xs) (unary (n+1)) l).trans (at_set ..)) (at_set ..)
    have t := Runs.again (t:=more i) (by simp [Test.on,more,h]) a e
    rw [disjoint (set s i xs) _ _ (Ne.symm l),set_set,set_set,
      show n+1+xs.length=n+(b::xs).length by simp;omega] at t
    exact t.moreTime (by simp;omega)

theorem Calc.length (a : Calc E u) : Num E (fun x => (u x).length) := by
  intro k l
  obtain ⟨c,p,cp,exe⟩ := a (k+1) (by omega)
  refine ⟨c ;; measure (k+1) k,_,cp.add ((cp.mul (.const 3)).add (.const 1)),fun x s h => ?_⟩
  have t := exe x s (h.raise (by omega))
  have b := t.length (k+1)
  simp only [at_set,h.blank _ (by omega : k ≤ k+1),List.length_nil,Nat.zero_add] at b
  have e := measure_ok (by omega : k+1≠k) (at_set s (k+1) (u x))
    (show set s (k+1) (u x) k = unary 0 by simp [h.blank k (Nat.le_refl _)])
  rw [set_set,show set s (k+1) []=s from h.blank (k+1) (by omega) ▸ set_self s (k+1),Nat.zero_add] at e
  exact t.seq (e.moreTime (by omega))

theorem Calc.append (a : Calc E u) (b : Calc E v) : Calc E (fun x => u x ++ v x) := by
  intro k l
  obtain ⟨c,p,cp,r⟩ := b k l
  obtain ⟨d,q,cq,g⟩ := a (k+1) (by omega)
  refine ⟨c ;; d ;; send (k+1) k (k+2),_,cp.add (cq.add ((cq.mul (.const 8)).add (.const 2))),
    fun x s h => ?_⟩
  have u' := h.write l (v x)
  have e := g x _ u'
  have sz := e.length (k+1)
  simp only [at_set,u'.blank _ (Nat.le_refl _),List.length_nil,Nat.zero_add] at sz
  have y := Runs.send_ok (by omega : k+1≠k) (by omega : k+1≠k+2) (by omega : k≠k+2)
    (at_set (set s k (v x)) (k+1) (u x)) (by simp : set (set s k (v x)) (k+1) (u x) k=v x)
    (by simp [h.blank (k+2) (by omega)])
  rw [set_set,show set (set s k (v x)) (k+1) []=set s k (v x) from
    u'.blank _ (Nat.le_refl _) ▸ set_self _ _,set_set] at y
  exact (r x s h).seq (e.seq (y.moreTime (by omega)))

theorem unary_add (m n : Nat) : unary (m+n) = unary m ++ unary n := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.succ_add,unary_succ,unary_succ,ih,List.cons_append]

theorem Num.add (p : Num E f) (q : Num E g) : Num E (fun x => f x+g x) :=
  (Calc.append p q).eq (by intro x; rw [unary_add])

theorem Calc.loop (count : Num E f) (start : Calc E (fun x => state x 0))
    (sz : Small E.size cap) (bd : ∀ x j, j ≤ f x → (state x j).length ≤ cap x)
    (body : ∀ {Y : Type} {G : Env Y} {r : Y → X} {j : Y → Nat},
      Ext E G r → (∀ y, j y < f (r y)) → Num G j →
      Calc G (fun y => state (r y) (j y)) → Calc G (fun y => state (r y) (j y+1))) :
    Calc E (fun x => state x (f x)) := by
  apply Calc.iterate count start sz bd
  intro Y G r j e h a
  exact body e h (((count.lift e).sub a.succ).eq (by intro y; have := h y;omega))

theorem Num.loop {v : X → Nat → Nat} (count : Num E f) (start : Num E (fun x => v x 0))
    (sz : Small E.size cap) (bd : ∀ x j, j ≤ f x → v x j ≤ cap x)
    (body : ∀ {Y : Type} {G : Env Y} {r : Y → X} {j : Y → Nat},
      Ext E G r → (∀ y, j y < f (r y)) → Num G j →
      Num G (fun y => v (r y) (j y)) → Num G (fun y => v (r y) (j y+1))) :
    Num E (fun x => v x (f x)) :=
  Calc.loop (state:=fun x k => unary (v x k)) count start sz (by simpa) body

theorem Num.mul (p : Num E f) (q : Num E g) : Num E (fun x => f x*g x) := by
  apply Num.loop (v:=fun x j => f x*j) q ((Num.const 0).eq (by simp)) (p.size.mul q.size)
    (fun x _ h => Nat.mul_le_mul_left _ h)
  intro Y G r j e _ _ t
  exact (t.add (p.lift e)).eq (by intro y; rw [Nat.mul_succ])

end Uniform
