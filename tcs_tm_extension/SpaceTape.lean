import SpaceLoop

/-! During an empty pop the head stays in place. This matters for
unbounded runs because repeated pops must not drift through blank tape. -/
namespace Uniform
open Counting
variable {X Y Z : Type} {μ : X → Nat} {f g h : X → Nat} {m n k i j : Nat}
variable {E : Env X} {G : Env Y} {F : Env Z} {r : Y → X}
variable {u v w : X → Word} {x : X} {s : Bank}
variable {a b : X → Bool}
open Wiring.Rows
variable {A B : Type} {enc : A → Word} {src : B → Word} {r₁ r₂ : A → Nat}
namespace TM
variable {p : Program} {t : Tape} {a : Action} {r₀ : Store} {b : Bool} {prog : Machine}

namespace Fixed

def Keeps (m : Nat) (w : Word) (t : Tape) :=
  ∃ l r : Nat, t = ⟨List.replicate l none,w.map some ++ List.replicate r none⟩ ∧
    l+w.length ≤ m ∧ r ≤ 1

theorem beginTape {w : Word} (g : w.length ≤ m) : Keeps m w (.start w) :=
  ⟨0,0,by simp [Tape.start],by simpa using g,by decide⟩

theorem Keeps.rep {w : Word} (h : Keeps m w t) : Represents w t := by
  obtain ⟨l,r,g,_⟩ := h; exact ⟨l,r,g⟩

theorem Keeps.bound {w : Word} (h : Keeps m w t) : t.area ≤ m+1 := by
  obtain ⟨l,r,rfl,c,e⟩ := h
  simp [Tape.area];omega

theorem Keeps.hold {w : Word} (h : Keeps m w t) (d : Nat) :
    Keeps m w (t.apply ⟨t.read,.stay,d⟩) := by
  obtain ⟨l,r,rfl,c,e⟩ := h
  cases w with
  | nil =>
    cases r with
    | zero => exact ⟨l,1,rfl,c,Nat.le_refl _⟩
    | succ r => exact ⟨l,r+1,rfl,c,e⟩
  | cons x w => exact ⟨l,r,rfl,c,e⟩

theorem Keeps.lower {w : Word} (h : Keeps m w t) (d : Nat) :
    Keeps m w.tail (t.apply ⟨none,if t.read.isSome then .right else .stay,d⟩) := by
  obtain ⟨l,r,rfl,c,e⟩ := h
  cases w with
  | nil =>
    cases r with
    | zero => exact ⟨l,1,rfl,c,Nat.le_refl _⟩
    | succ r => exact ⟨l,r+1,rfl,c,e⟩
  | cons x w =>
    exact ⟨l+1,r,rfl,by simp only [List.length_cons,List.tail_cons] at *;omega,e⟩

theorem Keeps.raise {w : Word} (h : Keeps m w t) (k d : Nat) (b : Bool) (u : (b::w).length ≤ m) :
    Keeps m (b::w) ((t.apply ⟨t.read,.left,k⟩).apply ⟨some b,.stay,d⟩) := by
  obtain ⟨l,r,rfl,c,e⟩ := h
  have eq : (List.replicate l (none : Sym)).tail=List.replicate (l-1) none := by
    cases l <;> rfl
  cases w with
  | nil =>
    cases r with
    | zero => exact ⟨l-1,1,by simp [Tape.apply,eq,Tape.read],by simp only [List.length_cons] at *;omega,by omega⟩
    | succ r => exact ⟨l-1,r+1,by simp [Tape.apply,eq,Tape.read,List.replicate_succ],by simp only [List.length_cons] at *;omega,e⟩
  | cons x w => exact ⟨l-1,r,by simp [Tape.apply,eq,Tape.read],by simp only [List.length_cons] at *;omega,by omega⟩

def first (i : Nat) (a : Inst) : Rule where
  tape := address a
  delta s :=
    match a with
    | .move (.push _ _) _ => ⟨s,.left,2*i+1⟩
    | .move (.pop _) _ => ⟨none,if s.isSome then .right else .stay,2*i+1⟩
    | _ => ⟨s,.stay,2*i+1⟩

def translate : Nat → Machine → Program
  | _,[] => []
  | i,a::as => first i a :: second a :: translate (i+1) as

@[simp] theorem translate_len (i : Nat) (p : Machine) : (translate i p).length=2*p.length := by
  induction p generalizing i with
  | nil => rfl
  | cons a p ih => simp [translate,ih];omega

theorem instructions {a : Inst} (e : prog[j]?=some a) (i : Nat) :
    (translate i prog)[2*j]?=some (first (i+j) a) ∧
    (translate i prog)[2*j+1]?=some (second a) := by
  induction prog generalizing i j with
  | nil => simp at e
  | cons b p ih =>
    cases j with
    | zero => simp at e; subst b; exact ⟨rfl,rfl⟩
    | succ j =>
      have v := ih (j:=j) (by simpa using e) (i+1)
      rw [show i+1+j=i+(j+1) by omega] at v
      rw [Nat.mul_succ];exact v

end Fixed
end TM
end Uniform
