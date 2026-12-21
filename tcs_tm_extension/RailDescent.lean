import RailJoin

/-! Select the period and the next job, removing a coarsest level on
a grid subdivision. Neither the full trace nor the full plan is stored. -/
namespace Uniform
open Counting
variable {X Y Z : Type} {μ : X → Nat} {f g h : X → Nat} {m n k i j : Nat}
variable {E : Env X} {G : Env Y} {F : Env Z} {r : Y → X}
variable {u v w : X → Word} {x : X} {s : Bank}
variable {a b : X → Bool}
open Unified.Rails.Endpoint RN Wiring.Phase Wiring.Phase.Guards Wiring.Phase.Guards.Front
namespace Rail
variable {I : X → Instance} {J : Instance} {σ : Bool} {φ : X → Rank.Format}
variable {ax ay : Fin 3} {z t : X → Int} {d : X → Rat} {U : X → Unified.Gate 3}
variable {L : X → Rule} {r₁ r₂ : (x : X) → Row (I x)}
open Input
variable {S T : X → List Nat} {U₁ U₂ : X → List Run} {l : X → Run}
variable {label : X → Nat → Nat} {k₁ k₂ : X → Nat} {τ : X → Run × List Run}
open Return
namespace Engine
variable {B : X → Book} {K : Book} {p q : (x : X) → Cell (B x)}

def repeatStep (pre : Word) (p a n : Nat) :=
  if 2*p≤n then
    invoke (callOn pre a p) (powerUp (n/p) (callOn pre (a+n/p*p) (n-n/p*p)))
  else invoke (callOn pre a n) echo

theorem repeatStep_fast (z : Calc E u) (p : Binary E h) (l : Binary E f) (n : Binary E g) :
    Written E (fun x => repeatStep (u x) (h x) (f x) (g x)) := by
  have m := n.div p
  have w := m.mul p
  apply (Written.choose (p.double.le n) (.invoke (callOnFast z l p)
    (powerFast m (callOnFast z (l.add w) (n.sub w))))
      (.invoke (callOnFast z l n) (.const echo))).eq
  intro x;simp [repeatStep]

def nextPre (e d : Nat) (S : List Nat) (t : Nat) :=
  if t≤e+1 then scan else splitAt (t-1) (recur e d (S.erase t))

def dive (e d : Nat) (S : List Nat) (a n : Nat) :=
  if d=0 then repeatStep scan 2 a n else
    let t := coarsest e S
    repeatStep (nextPre e (d-1) S t) (periodSteps e t) a n

theorem nextPre_fast (e : Num E f) (d : Num E g) (v : LevelsList E S)
    (h : ∀x, (S x).Nodup) (t : Num E k₁) :
    Calc E (fun x => nextPre (f x) (g x) (S x) (k₁ x)) :=
  ((t.le e.succ).ite (.const scan)
    (splitFast t.pred (recurFast e d (v.erase h t)))).eq (by simp [nextPre])

theorem dive_fast (e : Num E f) (d : Num E g) (v : LevelsList E S)
    (h : ∀x,(S x).Nodup) (a : Binary E k₁) (n : Binary E k₂) :
    Written E (fun x => dive (f x) (g x) (S x) (k₁ x) (k₂ x)) := by
  have t := v.max e
  have pre := nextPre_fast e d.pred v h t
  apply (Written.choose d.zeroTest (repeatStep_fast (.const scan) (.const 2) a n)
    (repeatStep_fast pre (t.sub e).twoPow.double a n)).eq
  intro x;simp [dive,periodSteps]

structure Descent where
  word : Word
  e : Nat
  depth : Nat
  levels : List Nat
  unique : levels.Nodup
  a : Nat
  n : Nat

def descending := family (V:=Descent) Descent.word
  (fun d => TM.wrap (unary d.e) (TM.wrap (unary d.depth)
    (TM.wrap (block unary d.levels) (coord d.a d.n))))
  (fun d => dive d.e d.depth d.levels d.a d.n)

theorem descending_quick : Quick descending := by
  apply family_quick
  intro X E t _ w
  obtain ⟨e,p⟩ := TM.split_wrap (u:=fun x => unary (t x).e)
    (v:=fun x => TM.wrap (unary (t x).depth)
      (TM.wrap (block unary (t x).levels) (coord (t x).a (t x).n))) w
  obtain ⟨d,q⟩ := TM.split_wrap (u:=fun x => unary (t x).depth)
    (v:=fun x => TM.wrap (block unary (t x).levels) (coord (t x).a (t x).n)) p
  obtain ⟨u,s⟩ := TM.split_wrap (u:=fun x => block unary (t x).levels)
    (v:=fun x => coord (t x).a (t x).n) q
  obtain ⟨a,n⟩ := (coordinates (f:=fun x => (t x).a) (g:=fun x => (t x).n)).mp s
  exact dive_fast (S:=fun x => (t x).levels) (readUnary e) (readUnary d)
    u (fun x => (t x).unique) a n

end Engine
end Rail
end Uniform
