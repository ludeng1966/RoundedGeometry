import RailPartition
import ReturnTable

/-! Wire format of control records for the phase evaluator. The
original word remains on tape zero for the entire computation. -/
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

structure Book where
  word : Word
  obj : Instance
  decoded : readBits3 word=some obj
  ok : obj.Legal

def bits (s : Word) := 2*s.length+3
abbrev Cell (B : Book) := Option (Slices.State (Row B.obj))
def data (B : Book) (p : Cell B) := Border.record (bits B.word) p
def empty (w : Word) := Border.record (n:=0) (bits w) none

def labelKey (i : Nat) := header i
def coord (a n : Nat) := TM.wrap (binary a) (binary n)
def callOn (pre : Word) (a n : Nat) := pre ++ coord a n

def echo := labelKey 0
def scan := labelKey 1
def merge (j : Nat) (next : Bool) (x : Word) :=
  labelKey 2 ++ (next::TM.wrap (binary j) (TM.wrap x []))
def group (pre : Word) (R : List Run) :=
  labelKey 3 ++ TM.wrap pre (block runWord R)
def afterFirst (z : Run) (tail : Word) :=
  labelKey 4 ++ TM.wrap (runWord z) (TM.wrap tail [])
def powerUp (m : Nat) (tail : Word) :=
  labelKey 5 ++ TM.wrap (binary m) (TM.wrap tail [])
def segment := labelKey 6
def recur (e d : Nat) (S : List Nat) :=
  labelKey 7 ++ TM.wrap (unary e) (TM.wrap (unary d) (TM.wrap (block unary S) []))
def splitAt (t : Nat) (pre : Word) :=
  labelKey 8 ++ TM.wrap (unary t) (TM.wrap pre [])
def finish := labelKey 9

theorem reading {B : X → Book} (b : Calc E (fun x => (B x).word)) :
    Site E (fun x => (B x).obj) :=
  of_word b (fun x => (B x).decoded) (fun x => (B x).ok)

theorem bitWidth (b : Calc E u) : Num E (fun x => bits (u x)) :=
  ((Num.const 2).mul b.length).add (.const 3)

theorem emptyCalc (b : Calc E u) : Calc E (fun x => empty (u x)) :=
  (Border.Saved.empty (bitWidth b) (fun _ => 0)).data

theorem readUnary (w : Calc E (fun x => unary (f x))) : Num E f := w

theorem coordinates : Calc E (fun x => coord (f x) (g x)) ↔ Binary E f ∧ Binary E g := by
  constructor
  · intro z
    obtain ⟨u,v⟩ := TM.split_wrap (u:=fun x => binary (f x)) (v:=fun x => binary (g x)) z
    exact ⟨number u,number v⟩
  exact fun z => TM.wrap_fast z.1.write z.2.write

theorem callOnFast (p : Calc E u) (a : Binary E f) (n : Binary E g) :
    Calc E (fun x => callOn (u x) (f x) (g x)) :=
  p.append (coordinates.mpr ⟨a,n⟩)

theorem mergeFast (i : Binary E f) (t : Bit E a) (p : Calc E u) :
    Calc E (fun x => merge (f x) (a x) (u x)) :=
  (Calc.const _).append (t.cons (TM.wrap_fast i.write (TM.wrap_fast p (Calc.nil _))))

theorem groupFast (p : Calc E u) (q : Roster E (fun _ => runWord) U₁) :
    Calc E (fun x => group (u x) (U₁ x)) :=
  (Calc.const _).append (TM.wrap_fast p q.data)

theorem nextFast (a : ReadRun E l) (b : Calc E v) :
    Calc E (fun x => afterFirst (l x) (v x)) :=
  (Calc.const _).append (TM.wrap_fast (readRun.mpr a) (TM.wrap_fast b (Calc.nil _)))

theorem powerFast (a : Binary E f) (b : Calc E v) :
    Calc E (fun x => powerUp (f x) (v x)) :=
  (Calc.const _).append (TM.wrap_fast a.write (TM.wrap_fast b (Calc.nil _)))

theorem recurFast (a : Num E f) (n : Num E g) (b : LevelsList E S) :
    Calc E (fun x => recur (f x) (g x) (S x)) :=
  (Calc.const _).append (TM.wrap_fast a (TM.wrap_fast n
    (TM.wrap_fast b.view.data (Calc.nil _))))

theorem splitFast (a : Num E f) (b : Calc E v) :
    Calc E (fun x => splitAt (f x) (v x)) :=
  (Calc.const _).append (TM.wrap_fast a (TM.wrap_fast b (Calc.nil _)))

theorem wrap_append (a b c : Word) : TM.wrap a b ++ c = TM.wrap a (b++c) := by
  simp [TM.wrap]

end Engine
end Rail
end Uniform
