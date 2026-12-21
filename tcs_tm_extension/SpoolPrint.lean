import SpoolFrame

/-! Append a bounded local chunk without looking at the previous output.
The accumulating tape is read in full only at termination. -/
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

def put (k : Nat) (v : Word) (s : Bank) := set s k v.reverse

theorem empty {d b q l f y r : Word} (m : 7≤k) :
    set (regs d b q l f y r) k [] = regs d b q l f y r := by
  have e : regs d b q l f y r k=[] := by
    match k with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 => omega
    | k+7 => rfl
  exact e ▸ set_self _ _

def append (k : Nat) (h₀ : Code) := h₀ ;; pop 6 ;; transfer 5 k

theorem append_ok (a : h₀.bound≤k) (m : 7≤k)
    (h : Runs h₀ (fresh d q l) (ready d q l (done z)) n) (v : Word) :
    Runs (append k h₀) (put k v (fresh d q l)) (put k (v++z) (fresh d q l))
      (n+(1+(z.length*4+1))) := by
  have b := (Runs.pop_ok (i:=6) (s:=ready d q l (done z)) (w:=[false]) rfl)
  unfold ready done at b
  dsimp only at b
  rw [regs6] at b
  have r := h.frame a v.reverse
  have u := b.frame (k:=k) (by change 7≤k;omega) v.reverse
  have ck : 5≠k := by omega
  have t := Runs.transfer_ok (s:=set (regs d [true] q l [] z []) k v.reverse)
    ck (x:=z) ((off_set _ _ ck).trans rfl) (at_set ..)
  rw [disjoint _ _ _ ck.symm,regs5,set_set,← List.reverse_append] at t
  exact r.seq (u.seq t)

def close (k : Nat) := transfer k 4 ;; send 2 4 5 ;; send 4 2 5

theorem close_ok (m : 7≤k) (d y v : Word) :
    Runs (close k) (put k v (ended d y)) (ended d (y++v))
      (v.length*12+y.length*16+5) := by
  have t := Runs.transfer_ok (s:=set (regs d [] y [] [] [] []) k v.reverse)
    (j:=4) (show k≠4 by omega) (at_set ..) (y:=[]) ((off_set _ _ (by omega)).trans rfl)
  rw [set_set,empty m,regs4,List.reverse_reverse,List.append_nil,List.length_reverse] at t
  have a := Runs.send_ok (i:=2) (j:=4) (k:=5) (by decide) (by decide) (by decide)
    (s:=regs d [] y [] v [] []) (x:=y) (y:=v) rfl rfl rfl
  rw [regs2,regs4] at a
  have b := Runs.send_ok (i:=4) (j:=2) (k:=5) (by decide) (by decide) (by decide)
    (s:=regs d [] [] [] (y++v) [] []) (x:=y++v) (y:=[]) rfl rfl rfl
  rw [regs4,regs2,List.append_nil,List.length_append] at b
  exact (t.seq (a.seq b)).moreTime (by omega)

end Spool
end Uniform
