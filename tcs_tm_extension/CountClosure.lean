import CountPad

/-! Disjoint choice with one selector bit. Padding is independently
verified inside each branch. -/
namespace Uniform
open Counting
variable {X Y Z : Type} {μ : X → Nat} {f g h : X → Nat} {m n k i j : Nat}
variable {E : Env X} {G : Env Y} {F : Env Z} {r : Y → X}
variable {u v w : X → Word} {x : X} {s : Bank}
variable {a b : X → Bool}
open Wiring.Rows
variable {A B : Type} {enc : A → Word} {src : B → Word} {r₁ r₂ : A → Nat}
variable {t t₁ t₂ : A → Word → Bool}

def chooseTest (r s : Nat) (t u : Word → Bool) (w : Word) :=
  let n := max r s
  if w[n]?.getD false then padded s u (w.take n) else padded r t (w.take n)

theorem choose_count (r s : Nat) (t u : Word → Bool) :
    tally (max r s+1) (chooseTest r s t u) = tally r t + tally s u := by
  rw [tally_step,← pad_count t (Nat.le_max_left r s),← pad_count u (Nat.le_max_right r s)]
  congr 1
  · apply tally_eq; intro w e
    simp [chooseTest,← e]
  apply tally_eq; intro w e
  simp [chooseTest,← e]

theorem Counts.add (p : Counts enc r₁) (q : Counts enc r₂) :
    Counts enc (fun x => r₁ x + r₂ x) := by
  obtain ⟨r,t,a,b,d⟩ := p
  obtain ⟨s,u,e,f,g⟩ := q
  refine ⟨fun x => max (r x) (s x)+1,fun x => chooseTest (r x) (s x) (t x) (u x),?_,?_,?_⟩
  · intro Y G x h
    exact ((a.bind (a:=x) h).max (e.bind (a:=x) h)).succ
  · intro Y G x w h i l
    have m := (a.bind (a:=x) h).max (e.bind (a:=x) h)
    have j := i.take m
    exact (i.get m false).select
      (f.pad e (a:=x) h j (by intro y; simp [l]; omega))
      (b.pad a (a:=x) h j (by intro y; simp [l]; omega))
  intro x; rw [choose_count,d,g]

theorem Counts.comp {a : B → A} (p : Counts enc r₁)
    (f : Fast src (fun x => enc (a x))) : Counts src (fun x => r₁ (a x)) := by
  obtain ⟨r,t,h,b,k⟩ := p
  refine ⟨fun x => r (a x),fun x => t (a x),?_,?_,fun x => k (a x)⟩
  · intro Y G x p
    exact h.bind (a:=fun y => a (x y)) (f (x:=x) p)
  intro Y G x w p z l
  exact b (x:=fun y => a (x y)) (f (x:=x) p) z l

theorem Counts.zero (enc : A → Word) : Counts enc (fun _ => 0) :=
  ⟨fun _ => 0,fun _ _ => false,fun _ => Calc.const _,fun _ _ _ => .const _,fun _ => rfl⟩

theorem Counts.one (enc : A → Word) : Counts enc (fun _ => 1) :=
  ⟨fun _ => 0,fun _ _ => true,fun _ => Calc.const _,fun _ _ _ => .const _,fun _ => rfl⟩

theorem Counts.all (p : Unary enc r₁) : Counts enc (fun x => 2^(r₁ x)) :=
  ⟨r₁,fun _ _ => true,p,fun _ _ _ => .const _,fun _ => tally_true _⟩

theorem Sharp.gap (p : Sharp enc r₁) : Gap enc (fun x => r₁ x) :=
  ⟨_,_,p,(Counts.zero enc).sharp,by simp⟩

end Uniform
