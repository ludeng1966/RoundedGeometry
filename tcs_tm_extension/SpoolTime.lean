import SpoolTrace

/-! A single finite program returns its ordinary value followed by
the streamed output. The one final tape pass costs at most a constant
multiple of the steps that populated the two output stacks. -/
namespace Uniform
open Counting
variable {X Y Z : Type} {μ : X → Nat} {f g h : X → Nat} {m n k i j : Nat}
variable {E : Env X} {G : Env Y} {F : Env Z} {r : Y → X}
variable {u v w : X → Word} {x : X} {s : Bank}
variable {a b : X → Bool}
open Return
namespace Spool
variable {q y d z l v₀ v₁ v₂ v₃ : Word} {R P : Return.Rule} {α : X → Action}
variable {c h₀ : Code} {t t₀ : Nat → Nat} {B : Nat}

def printer (k : Nat) (c h₀ : Code) := runCode (procedure k c h₀) ;; close k

theorem Trace.begin (e : Trace R P d B [] y [] v₁ n) (g : Far k c h₀)
    (p : Poly (charge t t₀)) (ic : Implements R c t) (ih : Implements P h₀ t₀) :
    Runs (runCode (procedure k c h₀)) (inputs d []) (put k v₁ (ended d y))
      (n*charge t t₀ (d.length+B)+2) := by
  have a : inputs d [] = regs d [] [] [] [] [] [] := by
    funext i
    match i with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 => rfl
    | i+7 => simp [inputs,regs]
  have l : 1≠k := by have := g.start;omega
  have w := Runs.push_ok (s:=regs d [] [] [] [] [] []) (i:=1) (w:=[]) rfl true
  rw [regs1] at w
  have j := e.run g p ic ih none (s:=put k v₁ (ended d y)) (m:=1)
    (.exit (by simp only [Test.on,Uniform.more,put,off_set _ _ l];rfl))
  have v : put k [] (fresh d [] (pending none))=regs d [true] [] [] [] [] [] :=
    empty g.start
  rw [v] at j
  rw [a]
  exact (w.seq j).moreTime (by have : debt none=0 := rfl;omega)

theorem Trace.total (e : Trace R P d B [] y [] v₁ n) (g : Far k c h₀)
    (p : Poly (charge t t₀)) (ic : Implements R c t) (ih : Implements P h₀ t₀) :
    Runs (printer k c h₀) (inputs d []) (ended d (y++v₁))
      (n*(29*charge t t₀ (d.length+B))+63) := by
  have l := g.start
  have w := e.begin g p ic ih
  have a := w.length 2
  have b := w.length k
  have h : inputs d [] k=[] := by simp [inputs,show k≠0 by omega,show k≠1 by omega]
  rw [put,off_set _ _ (show 2≠k by omega)] at a
  rw [put,at_set,List.length_reverse,h,List.length_nil,Nat.zero_add] at b
  change y.length≤0+_ at a
  exact (w.seq (close_ok l d y v₁)).moreTime (by rw [Nat.mul_left_comm n 29];omega)

theorem time (h : Quick R) (p : Quick P) (small : Small (fun x => (u x).length) g)
    (ev : ∀ x, Trace R P (u x) (g x) [] (v x) [] (w x) (f x)) :
    Timed u (fun x => v x++w x) (fun x => f x+1) := by
  obtain ⟨c,t,pt,ic⟩ := h.compile
  obtain ⟨h₀,t₀,ph,ih⟩ := p.compile
  obtain ⟨q,b,l⟩ := small
  have z : Poly (charge t t₀) := pt.add ph
  have r := (Poly.const 29).mul z
  refine ⟨TM.compile (printer (outside c h₀) c h₀).machine,_,
    (Poly.const 2).mul ((r.comp (Poly.arg.add b)).add (.const 63)),fun x => ?_⟩
  apply (translated ((ev x).total (far c h₀) z ic ih)).later
  have a := Nat.mul_le_mul_left (f x) (r.mono (Nat.add_le_add_left (l x) (u x).length))
  dsimp only at a
  rw [Nat.mul_left_comm (f x+1) 2]
  apply Nat.mul_le_mul_left
  rw [Nat.succ_mul (f x),Nat.mul_add (f x)]
  omega

end Spool
end Uniform
