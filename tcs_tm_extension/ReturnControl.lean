import ReturnStack

/-! One control transition reuses its temporary registers. An empty
stack at a return is the unique outermost exit. -/
namespace Uniform
open Counting
variable {X Y Z : Type} {μ : X → Nat} {f g h : X → Nat} {m n k i j : Nat}
variable {E : Env X} {G : Env Y} {F : Env Z} {r : Y → X}
variable {u v w : X → Word} {x : X} {s : Bank}
variable {a b : X → Bool}
namespace Return
variable {w₀ z u₀ f₀ g₀ h₀ k₀ l₀ : Word}

structure Action where
  call : Bool
  target : Word
  frame : Word

def done (w : Word) : Action := ⟨false,w,[]⟩
def invoke (u f : Word) : Action := ⟨true,u,f⟩

def update := drain 2 ;; send 5 2 7
-- Test the call bit before removing it.
def handle := Code.cond (high 6) (pop 6 ;; save)
    (pop 6 ;; .cond (more 3) restore (pop 1))

def fresh (w q l : Word) := regs w [true] q l [] [] []
def ended (w y : Word) := regs w [] y [] [] [] []

def ready (w q l : Word) (a : Action) :=
  regs w [true] q l a.frame a.target [a.call]

theorem update_ok (w q l : Word) (a : Action) :
    Runs update (ready w q l a) (regs w [true] a.target l a.frame [] [a.call])
      (q.length*2+1 + (a.target.length*8+2)) := by
  have t := Runs.drain_ok (i:=2) (s:=ready w q l a) (x:=q) rfl
  unfold ready at t
  rw [regs2] at t
  have j := Runs.send_ok (i:=5) (j:=2) (k:=7) (by decide) (by decide) (by decide)
    (s:=regs w [true] [] l a.frame a.target [a.call]) (x:=a.target) (y:=[]) rfl rfl rfl
  rw [regs5,regs2,List.append_nil] at j
  exact t.seq j

def dispatch := update ;; handle

def price (q : Word) (a : Action) := q.length*2+a.target.length*8+a.frame.length*6+12

theorem descend (w q l u f : Word) :
    Runs dispatch (ready w q l (invoke u f)) (fresh w u (bury f l)) (price q (invoke u f)) := by
  have t := Runs.pop_ok (i:=6) (s:=regs w [true] u l f [] [true]) (w:=[true]) rfl
  rw [regs6] at t
  have h : Runs handle (regs w [true] u l f [] [true]) (fresh w u (bury f l))
      (1+(6*f.length+2)+1) := Runs.yes rfl (t.seq (save_ok ..)) _
  exact ((update_ok w q l (invoke u f)).seq h).moreTime (by simp [price,invoke];omega)

theorem ascend (w q l y f : Word) :
    Runs dispatch (ready w q (bury f l) (done y)) (fresh w (f++y) l)
      (price q (done y)+5*f.length) := by
  have t := Runs.pop_ok (i:=6) (s:=regs w [true] y (bury f l) [] [] [false]) (w:=[false]) rfl
  rw [regs6] at t
  have h : Runs handle (regs w [true] y (bury f l) [] [] [false]) (fresh w (f++y) l)
      (1+(5*f.length+2+1)+1) := Runs.no rfl _ (t.seq (Runs.yes (buried f l) (restore_ok ..) _))
  exact ((update_ok w q (bury f l) (done y)).seq h).moreTime (by simp [price,done];omega)

theorem finish (w q y : Word) :
    Runs dispatch (ready w q [] (done y)) (ended w y) (price q (done y)) := by
  have t := Runs.pop_ok (i:=6) (s:=regs w [true] y [] [] [] [false]) (w:=[false]) rfl
  rw [regs6] at t
  have j := Runs.pop_ok (i:=1) (s:=fresh w y []) (w:=[true]) rfl
  unfold fresh at j
  rw [regs1] at j
  have h : Runs handle (regs w [true] y [] [] [] [false]) (ended w y)
      (1+(1+1)+1) := Runs.no rfl _ (t.seq (Runs.no rfl _ j))
  exact ((update_ok w q [] (done y)).seq h).moreTime (by simp [price,done];omega)

end Return
end Uniform
