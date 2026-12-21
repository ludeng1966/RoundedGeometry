import SpaceTranslate

/-! Serial depth-first evaluation of a prefix game. A pending right branch
carries exactly one saved answer from its left sibling. No game tree is stored. -/
namespace Uniform.Game
open Counting
variable {A B C X Y Z : Type} {s : A → Word} {t : B → Word} {G : Env X} {H : Env Y}
variable {p p₁ p₂ : A → Bool} {f g : A → Nat}
variable {u v w : Word} {m n i j k : Nat} {a b : Bool}
variable {q q₁ q₂ : A → Word} {V V₁ V₂ : A → Word → Bool}

open Space

structure Cursor where
  live : Bool
  back : Bool
  bit : Bool
  path : Word
  stack : Word

def Cursor.code (c : Cursor) :=
  if c.live then true::c.back::c.bit::TM.wrap c.path c.stack else [false,c.bit]

def enter (p v : Word) : Cursor := ⟨true,false,false,p,v⟩
def leave (p v : Word) (a : Bool) : Cursor := ⟨true,true,a,p,v⟩
def finish (a : Bool) : Cursor := ⟨false,false,a,[],[]⟩

def forward (q : Word) (V : Word → Bool) (c : Cursor) :=
  if c.path.length=q.length then leave c.path c.stack (V c.path.reverse)
  else enter (false::c.path) c.stack

def backtrack (q : Word) (c : Cursor) :=
  if c.path.isEmpty then finish c.bit
  else if c.path.headD false then
    leave c.path.tail c.stack.tail
      (join (q[c.path.tail.length]?.getD false) (c.stack.headD false) c.bit)
  else enter (true::c.path.tail) (c.bit::c.stack)

def advance (q : Word) (V : Word → Bool) (c : Cursor) :=
  if c.back then backtrack q c else forward q V c

def valid (q : Word) (c : Cursor) :=
  c.stack.length ≤ c.path.length ∧ c.path.length ≤ q.length

def follows (q : Word) (V : Word → Bool) (x y : Cursor) :=
  x.live=true ∧ valid q x ∧ valid q y ∧ advance q V x=y

theorem code_size {c : Cursor} (h : valid u c) : c.code.length ≤ u.length*3+4 := by
  unfold valid at h
  unfold Cursor.code;split <;> simp [TM.wrap] <;> omega

theorem traverse (q t : Word) (V : Word → Bool) (left : Word) (e : q=left++t)
    (p z : Word) (l : p.length=left.length) (v : z.length ≤ p.length) :
    Walk (follows q V) (enter p z)
      (leave p z (play t (fun x => V (p.reverse++x)))) := by
  induction t generalizing left p z with
  | nil =>
    subst q
    apply Walk.one
    simp [follows,valid,advance,enter,leave,forward,play,l,show z.length ≤ left.length by omega]
  | cons b t ih =>
    have eq : q.length=left.length+(t.length+1) := by simp [e]
    have idx : q[p.length]? = some b := by
      rw [l,e,List.getElem?_append_right (Nat.le_refl _)]
      simp
    have el : q=(left++[b])++t := by simp [e]
    have sub (d : Bool) (s : Word) (g : s.length ≤ p.length+1) :
        Walk (follows q V) (enter (d::p) s)
          (leave (d::p) s (play t (fun x => V (p.reverse++d::x)))) := by
      simpa using ih (left++[b]) el (d::p) s (by simp [l]) g
    have start : follows q V (enter p z) (enter (false::p) z) := by
      simp [follows,valid,advance,enter,forward,show p.length≠q.length by omega];omega
    let a := play t (fun x => V (p.reverse++false::x))
    let r := play t (fun x => V (p.reverse++true::x))
    have mid : follows q V (leave (false::p) z a) (enter (true::p) (a::z)) := by
      simp [follows,valid,advance,enter,backtrack,leave];omega
    have last : follows q V (leave (true::p) (a::z) r) (leave p z (join b a r)) := by
      simp [follows,valid,advance,backtrack,leave,idx];omega
    exact (((Walk.one start).join (sub false z (by omega))).join (.one mid)).join
      ((sub true (a::z) (by simp;omega)).join (.one last))

theorem complete (q : Word) (V : Word → Bool) :
    Walk (follows q V) (enter [] []) (finish (play q V)) := by
  have h : Walk (follows q V) (enter [] []) (leave [] [] (play q V)) := by
    simpa using traverse q q V [] rfl [] [] rfl (Nat.le_refl _)
  exact h.join (.one (by simp [follows,valid,leave,finish,advance,backtrack]))

end Uniform.Game
