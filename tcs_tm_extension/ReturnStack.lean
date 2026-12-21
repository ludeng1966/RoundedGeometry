import TapeContext

/-! A stack of pending continuations on one binary work tape.
Pushing and restoring a frame have a bound linear in the frame's own
length, independent of the unvisited suffix of the work tape. -/
namespace Uniform
open Counting
variable {X Y Z : Type} {μ : X → Nat} {f g h : X → Nat} {m n k i j : Nat}
variable {E : Env X} {G : Env Y} {F : Env Z} {r : Y → X}
variable {u v w : X → Word} {x : X} {s : Bank}
variable {a b : X → Bool}
namespace Return
variable {w₀ z u₀ f₀ g₀ h₀ k₀ l₀ : Word}

def regs (d b q l f y r : Word) : Bank
  | 0 => d
  | 1 => b
  | 2 => q
  | 3 => l
  | 4 => f
  | 5 => y
  | 6 => r
  | _ => []

@[simp] theorem regs1 (d b q l f y r v : Word) :
    set (regs d b q l f y r) 1 v = regs d v q l f y r := by
  funext j
  match j with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | _+7 => rfl

@[simp] theorem regs2 (d b q l f y r v : Word) :
    set (regs d b q l f y r) 2 v = regs d b v l f y r := by
  funext j
  match j with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | _+7 => rfl

@[simp] theorem regs3 (d b q l f y r v : Word) :
    set (regs d b q l f y r) 3 v = regs d b q v f y r := by
  funext j
  match j with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | _+7 => rfl

@[simp] theorem regs4 (d b q l f y r v : Word) :
    set (regs d b q l f y r) 4 v = regs d b q l v y r := by
  funext j
  match j with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | _+7 => rfl

@[simp] theorem regs5 (d b q l f y r v : Word) :
    set (regs d b q l f y r) 5 v = regs d b q l f v r := by
  funext j
  match j with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | _+7 => rfl

@[simp] theorem regs6 (d b q l f y r v : Word) :
    set (regs d b q l f y r) 6 v = regs d b q l f y v := by
  funext j
  match j with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | _+7 => rfl

def pairUp : Word → Word → Word
  | [],l => l
  | b::bs,l => true::b::pairUp bs l

theorem pairUp_append (a b l : Word) : pairUp (a++b) l = pairUp a (pairUp b l) := by
  induction a <;> simp [pairUp, *]

def bury (f l : Word) := pairUp f.reverse (false::l)

def saveLoop := Code.loop (more 4)
  (.cond (high 4) (push 3 true) (push 3 false) ;; push 3 true ;; pop 4)

def save := push 3 false ;; saveLoop

def restoreLoop := Code.loop (high 3)
  (pop 3 ;; .cond (high 3) (push 2 true) (push 2 false) ;; pop 3)

def restore := restoreLoop ;; pop 3

theorem saving (d b q l f y r : Word) :
    Runs saveLoop (regs d b q l f y r) (regs d b q (pairUp f.reverse l) [] y r)
      (6*f.length+1) := by
  induction f generalizing l with
  | nil => exact .exit rfl
  | cons a f ih =>
    have t := Runs.mirror_one (s:=regs d b q l (a::f) y r) (i:=4) (b:=a) (x:=f) rfl 3
    rw [regs3] at t
    have g := Runs.push_ok (i:=3) (s:=regs d b q (a::l) (a::f) y r) (w:=a::l) rfl true
    rw [regs3] at g
    have j := Runs.pop_ok (i:=4) (s:=regs d b q (true::a::l) (a::f) y r) (w:=a::f) rfl
    rw [regs4] at j
    have u := Runs.again (t:=more 4) rfl (t.seq (g.seq j)) (ih (true::a::l))
    rw [List.reverse_cons,pairUp_append]
    exact u.moreTime (by simp;omega)

theorem save_ok (d b q l f y r : Word) :
    Runs save (regs d b q l f y r) (regs d b q (bury f l) [] y r) (6*f.length+2) := by
  have h := Runs.push_ok (i:=3) (s:=regs d b q l f y r) (w:=l) rfl false
  rw [regs3] at h
  exact (h.seq (saving ..)).moreTime (by omega)

theorem restoring (d b q l f y r : Word) :
    Runs restoreLoop (regs d b q (pairUp f (false::l)) [] y r)
      (regs d b (f.reverse++q) (false::l) [] y r) (5*f.length+1) := by
  induction f generalizing q with
  | nil => exact .exit rfl
  | cons a f ih =>
    let v := pairUp f (false::l)
    have t := Runs.pop_ok (i:=3) (s:=regs d b q (true::a::v) [] y r) (w:=true::a::v) rfl
    rw [regs3] at t
    have g := Runs.mirror_one (s:=regs d b q (a::v) [] y r) (i:=3) (b:=a) (x:=v) rfl 2
    rw [regs2] at g
    have j := Runs.pop_ok (i:=3) (s:=regs d b (a::q) (a::v) [] y r) (w:=a::v) rfl
    rw [regs3] at j
    have u := Runs.again (t:=high 3) rfl (t.seq (g.seq j)) (ih (a::q))
    rw [List.reverse_cons,List.append_assoc,List.singleton_append]
    exact u.moreTime (by simp;omega)

theorem restore_ok (d b q l f y r : Word) :
    Runs restore (regs d b q (bury f l) [] y r) (regs d b (f++q) l [] y r)
      (5*f.length+2) := by
  have e := restoring d b q l f.reverse y r
  rw [List.reverse_reverse,List.length_reverse] at e
  have h := Runs.pop_ok (i:=3) (s:=regs d b (f++q) (false::l) [] y r) (w:=false::l) rfl
  rw [regs3] at h
  exact e.seq h

theorem buried (f l : Word) : (more 3).on (regs w₀ z u₀ (bury f l) f₀ g₀ h₀) := by
  unfold bury
  cases f.reverse <;> rfl

end Return
end Uniform
