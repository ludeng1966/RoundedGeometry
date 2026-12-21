import GameBool
import TuringRun

/-! Prefix padding by existential/universal pairs. One move in the
pair is ignored. The matrix projects the useful coordinates and
discards the trailing padding. This preserves truth. -/
namespace Uniform.Game
open Counting
variable {A B C X Y Z : Type} {s : A → Word} {t : B → Word} {G : Env X} {H : Env Y}
variable {p p₁ p₂ : A → Bool} {f g : A → Nat}
variable {u v w : Word} {m n i j k : Nat} {a b : Bool}

def alt : Nat → Word
  | 0 => []
  | n+1 => false::true::alt n

@[simp] theorem alt_len (n : Nat) : (alt n).length = 2*n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [alt,ih];omega

theorem alt_tail (n : Nat) : alt (n+1) = alt n ++ [false,true] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    conv => lhs; rw [alt,ih]
    rw [show alt (n+1) = false::true::alt n from rfl]
    rfl

def project : Word → Word → Word
  | [],_ => []
  | q::qs,w => w[q.toNat]?.getD false :: project qs (w.drop 2)

@[simp] theorem project_len (u w : Word) : (project u w).length = u.length := by
  induction u generalizing w with
  | nil => rfl
  | cons q u ih => simp [project,ih]

theorem project_get (u w : Word) (i : Nat) (h : i<u.length) :
    (project u w)[i]?.getD false = w[2*i+(u[i]?.getD false).toNat]?.getD false := by
  induction u generalizing i w with
  | nil => simp at h
  | cons q u ih =>
    cases i with
    | zero => cases q <;> rfl
    | succ i =>
      have l := ih (w.drop 2) i (by simpa using h)
      simp only [project,List.getElem?_cons_succ,l,List.getElem?_drop]
      rw [show 2*(i+1)+(u[i]?.getD false).toNat=2+(2*i+(u[i]?.getD false).toNat) by omega]

theorem play_alt (h : u.length ≤ n) (f : Word → Bool) :
    play (alt n) (fun w => f (project u w)) = play u f := by
  induction u generalizing n f with
  | nil => simp [project,play_const,play]
  | cons q u ih =>
    cases n with
    | zero => simp at h
    | succ n =>
      have a : u.length ≤ n := by simpa using h
      have d (b : Bool) := ih a (fun w => f (b::w))
      cases q <;> simp [alt,play,join,project,Bool.toNat,d]

theorem calc_alt {l : X → Nat} (p : Num G l) : Calc G (fun x => alt (l x)) := by
  apply Calc.loop (state:=fun _ j => alt j) p (Calc.nil _)
    ((Small.const 2).mul p.size) (by intro x j h; simp;omega)
  intro Y H r j _ _ _ t
  exact (t.append (.const [false,true])).eq (by intro y;rw [alt_tail])

theorem calc_project {q v : X → Word} (p : Calc G q) (a : Calc G v) :
    Calc G (fun x => project (q x) (v x)) := by
  apply Calc.ext (p.length.eq (by simp))
  intro Y H r j e h t
  have idx := ((Num.const 2).mul t).add ((p.lift e).get t false).toNat
  apply ((a.lift e).get idx false).eq
  intro y
  exact (project_get _ _ _ (by simpa using h y)).symm

end Uniform.Game
