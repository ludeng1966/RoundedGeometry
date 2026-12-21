import RailDescent

/-! Start a top-level segment or the at-most-35 subruns of a grid. -/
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

structure Part where
  book : Book
  a : Nat
  n : Nat
  fit : a+n≤H book.obj

def enter (I : Instance) (a n : Nat) :=
  let g := extract I
  invoke (callOn (recur (level g.fmt (g.anchor a)) (Cost.depth I) (g.levelsAt a n)) a n) echo

def entering := family (V:=Part) (fun t => t.book.word) (fun t => coord t.a t.n)
  (fun t => enter t.book.obj t.a t.n)

theorem entering_quick : Quick entering := by
  apply family_quick
  intro X E t b w
  have p := reading (B:=fun x => (t x).book) b
  obtain ⟨a,n⟩ := (coordinates (f:=fun x => (t x).a) (g:=fun x => (t x).n)).mp w
  have h x := Nat.le_trans (t x).fit (Nat.le_max_right 1 _)
  have e := p.baseLevel a (fun x => Nat.le_trans (Nat.le_add_right ..) (h x))
  have d := p.depth (p.runs b (fun x => (t x).book.decoded))
  exact Written.invoke (callOnFast (recurFast e d (p.levels a n h)) a n) (.const echo)

def sectionStep (I : Instance) (t : Nat) (pre : Word) (a n : Nat) :=
  invoke (group pre (partitionBy ((extract I).lattice a t) 35 a n)) echo

def gridding := family (V:=Part × Nat × Word) (fun g => g.1.book.word)
  (fun g => TM.wrap (unary g.2.1) (TM.wrap g.2.2 (coord g.1.a g.1.n)))
  (fun g => sectionStep g.1.book.obj g.2.1 g.2.2 g.1.a g.1.n)

theorem gridding_quick : Quick gridding := by
  apply family_quick
  intro X E t b w
  have p := reading (B:=fun x => (t x).1.book) b
  obtain ⟨s,v⟩ := TM.split_wrap (u:=fun x => unary (t x).2.1) (v:=fun x =>
    TM.wrap (t x).2.2 (coord (t x).1.a (t x).1.n)) w
  obtain ⟨c,d⟩ := TM.split_wrap (u:=fun x => (t x).2.2)
    (v:=fun x => coord (t x).1.a (t x).1.n) v
  obtain ⟨a,n⟩ := (coordinates (f:=fun x => (t x).1.a) (g:=fun x => (t x).1.n)).mp d
  exact Written.invoke (groupFast c (p.parts a n (readUnary s) (fun x => (t x).1.fit))) (.const echo)

theorem power70 (a : Num E f) : Binary E (fun x => 70^f x) := by
  apply Binary.loop (v:=fun _ j => 70^j) a (.const 1) (((Num.const 7).mul a).succ)
  · intro x j h
    have p : 70^j < 2^(7*j+1) := by
      rw [Nat.pow_succ,Nat.pow_mul]
      have v := Nat.pow_le_pow_left (show 70≤(2:Nat)^7 by decide) j
      have g := Nat.pow_pos (show 0<(2:Nat)^7 by decide) (n:=j)
      omega
    exact Nat.lt_of_lt_of_le p (Nat.pow_le_pow_right (by decide) (by omega))
  intro Y G r j _ _ _ b
  exact (b.mul (.const 70)).eq (by intro y;rw [Nat.pow_succ])

def rootJob (I : Instance) :=
  if H I=0 then callOn scan 0 1
  else if 2*H I≤Cost.goalCost I then callOn scan 0 (H I)
  else group segment ((extract I).runs (H I))

theorem root_fast (p : Site E I) (s : Calc E u) (b : ∀x,readBits3 (u x)=some (I x)) :
    Calc E (fun x => rootJob (I x)) := by
  have n := p.height
  have k := n.log.succ
  have runs := p.runs s b
  have f := ((k.binary.double.add (.const 281)).double.mul (power70 (p.depth runs))).add (.const 4)
  have r := n.double.le (runs.length.binary.mul f)
  apply ((n.same (.const 0)).ite (.const (callOn scan 0 1))
    (r.ite (callOnFast (.const scan) (.const 0) n) (groupFast (.const segment) runs))).eq
  intro x;simp [rootJob,Cost.goalCost,Cost.spans,Guards.steps];rfl

end Engine
end Rail
end Uniform
