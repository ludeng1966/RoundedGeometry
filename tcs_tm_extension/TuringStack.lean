import TuringControl

/-! Binary stacks on two-way tapes. Blank suffixes are retained.
The top is the scanned cell. Each stack instruction is implemented
by exactly two elementary tape transitions. -/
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

def Represents (w : Word) (t : Tape) :=
  ∃ l r : Nat, t = ⟨List.replicate l none, w.map some ++ List.replicate r none⟩

theorem rep_start (w : Word) : Represents w (.start w) := ⟨0,0,by simp [Tape.start]⟩

theorem blank_head (n : Nat) : (List.replicate n (none : Sym)).headD none = none := by
  cases n <;> rfl

theorem Represents.read {w : Word} (h : Represents w t) : t.read = w.head? := by
  obtain ⟨l,r,rfl⟩ := h
  cases w with
  | nil => exact blank_head r
  | cons => rfl

theorem Represents.output {w : Word} (h : Represents w t) : t.output=w := by
  obtain ⟨l,r,rfl⟩ := h
  unfold Tape.output; dsimp only
  induction w with
  | nil => cases r <;> rfl
  | cons b w ih =>
    simp [ih]

theorem Represents.hold {w : Word} (h : Represents w t) (d : Nat) :
    Represents w (t.apply ⟨t.read,.stay,d⟩) := by
  obtain ⟨l,r,rfl⟩ := h
  cases w with
  | nil =>
    cases r with
    | zero => exact ⟨l,1,rfl⟩
    | succ r => exact ⟨l,r+1,rfl⟩
  | cons x w => exact ⟨l,r,rfl⟩

theorem Represents.lower {w : Word} (h : Represents w t) (d : Nat) :
    Represents w.tail (t.apply ⟨none,.right,d⟩) := by
  obtain ⟨l,r,rfl⟩ := h
  cases w with
  | nil =>
    cases r with
    | zero => exact ⟨l+1,0,rfl⟩
    | succ r => exact ⟨l+1,r,rfl⟩
  | cons x w => exact ⟨l+1,r,rfl⟩

theorem Represents.raise {w : Word} (h : Represents w t) (k d : Nat) (b : Bool) :
    Represents (b::w) ((t.apply ⟨t.read,.left,k⟩).apply ⟨some b,.stay,d⟩) := by
  obtain ⟨l,r,rfl⟩ := h
  have eq : (List.replicate l (none : Sym)).tail=List.replicate (l-1) none := by
    cases l <;> rfl
  cases w with
  | nil =>
    cases r with
    | zero => exact ⟨l-1,1,by simp [Tape.apply,eq,Tape.read]⟩
    | succ r => exact ⟨l-1,r+1,by simp [Tape.apply,eq,Tape.read,List.replicate_succ]⟩
  | cons x w => exact ⟨l-1,r,by simp [Tape.apply,eq,Tape.read]⟩

def address : Inst → Nat
  | .test t _ _ => t.i
  | .move (.push i _) _ | .move (.pop i) _ => i
  | .move .skip _ => 0

def first (i : Nat) (a : Inst) : Rule where
  tape := address a
  delta s :=
    match a with
    | .move (.push _ _) _ => ⟨s,.left,2*i+1⟩
    | .move (.pop _) _ => ⟨none,.right,2*i+1⟩
    | _ => ⟨s,.stay,2*i+1⟩

def second (a : Inst) : Rule where
  tape := address a
  delta s :=
    match a with
    | .move (.push _ b) d => ⟨some b,.stay,2*d⟩
    | .move _ d => ⟨s,.stay,2*d⟩
    | .test t u v => ⟨s,.stay,2*(if t.see s then u else v)⟩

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

end TM
end Uniform
