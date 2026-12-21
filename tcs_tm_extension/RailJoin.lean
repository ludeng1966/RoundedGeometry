import RailSimple

/-! Summary processing at a return. The optional marked seam is
inserted before composing with the completed left subplan. -/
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
variable {B : X → Book} {K : Book} {p q : (x : X) → Cell (B x)}

def single (s : Book) (σ : Bool) (j : Nat) : Cell s :=
  some (leaf s.ok σ ((extract s.obj).seam j))

def link (s : Book) := Slices.chain (rowList s.obj)

def combined (s : Book) (σ : Bool) (j : Nat) (b : Bool) (x y : Cell s) :=
  link s x (link s (if b then single s σ j else none) y)

structure Junction where
  book : Book
  index : Nat
  keep : Bool
  left : Cell book
  right : Cell book
  valid : index < lengthY book.obj

def joining (σ : Bool) := family (V:=Junction) (fun j => j.book.word)
  (fun j => j.keep::TM.wrap (binary j.index) (TM.wrap (data j.book j.left) (data j.book j.right)))
  (fun j => done (data j.book (combined j.book σ j.index j.keep j.left j.right)))

theorem joining_quick (σ : Bool) : Quick (joining σ) := by
  apply family_quick
  intro X E t s q
  let B := fun x => (t x).book
  have u := reading (B:=B) s
  have k := bitWidth s
  have b : Bit E (fun x => (t x).keep) := q.head false
  obtain ⟨a,h⟩ := TM.split_wrap (u:=fun x => binary (t x).index)
    (v:=fun x => TM.wrap (data (B x) (t x).left) (data (B x) (t x).right)) q.tail
  obtain ⟨l,r⟩ := TM.split_wrap (u:=fun x => data (B x) (t x).left)
    (v:=fun x => data (B x) (t x).right) h
  have lhs : Border.Saved E (fun x => bits (B x).word) (fun x => (t x).left) := l
  have rhs : Border.Saved E (fun x => bits (B x).word) (fun x => (t x).right) := r
  have m := u.leaf (number a) (fun x => (t x).valid) k σ
  have z := Border.Saved.choose b m (Border.Saved.empty k (fun x => nRows (B x).obj))
  exact Written.done (lhs.join (z.join rhs u.count k) u.count k).data

structure Copies where
  book : Book
  count : Nat
  tail : Word
  value : Cell book
  width : Border.Short value

def many (s : Book) (m : Nat) (x : Cell s) :=
  DAG.power none x (link s) (DAG.binary (Guards.steps (H s.obj)) m)

def copying := family (V:=Copies) (fun t => t.book.word)
  (fun u => TM.wrap (binary u.count) (TM.wrap u.tail (data u.book u.value)))
  (fun u => invoke u.tail (merge 0 false (data u.book (many u.book u.count u.value))))

theorem copying_quick : Quick copying := by
  apply family_quick
  intro X E t s q
  let B := fun x => (t x).book
  have u := reading (B:=B) s
  obtain ⟨b,r⟩ := TM.split_wrap (u:=fun x => binary (t x).count)
    (v:=fun x => TM.wrap (t x).tail (data (B x) (t x).value)) q
  obtain ⟨a,v⟩ := TM.split_wrap (u:=fun x => (t x).tail)
    (v:=fun x => data (B x) (t x).value) r
  have z : Border.Saved E (fun x => bits (B x).word) (fun x => (t x).value) := v
  have h := z.repeat (fun x => (t x).width) u.count (bitWidth s)
    u.height.log.succ (number b)
  exact Written.invoke a (mergeFast (.const 0) (.const false) h.data)

structure Answer where
  book : Book
  value : Cell book
  fits : (Border.readResult value).1 < 2^bits book.word

def concluding := family (V:=Answer) (fun u => u.book.word)
  (fun u => data u.book u.value)
  (fun u => done (Border.output (Border.readResult u.value)))

theorem concluding_quick : Quick concluding := by
  apply family_quick
  intro X E t s q
  have p := reading (B:=fun x => (t x).book) s
  have a : Border.Saved E (fun x => bits (t x).book.word) (fun x => (t x).value) := q
  exact Written.done (a.result p.count (bitWidth s) (fun x => (t x).fits))

end Engine
end Rail
end Uniform
