import TapeFields

/-! Codes for the generator representation. Positive variable and
clause counts are unary and delimited by zero. Each literal stores
one sign bit and a little-endian index of floor(log₂ r)+1 bits. -/
namespace Uniform
open Counting
variable {X Y Z : Type} {μ : X → Nat} {f g h : X → Nat} {m n k i j : Nat}
variable {E : Env X} {G : Env Y} {F : Env Z} {r : Y → X}
variable {u v w : X → Word} {x : X} {s : Bank}
variable {a b : X → Bool}
open Wiring.Rows
variable {A B : Type} {enc : A → Word} {src : B → Word} {r₁ r₂ : A → Nat}
variable {t t₁ t₂ : A → Word → Bool}
variable {α : X → CNF} {m₁ : X → Mark}

theorem Num.log (p : Num E f) (l : ∀ x, 0<f x) : Num E (fun x => (f x).log2) := by
  apply Num.eq (f:=fun x => Min.min (f x) (f x).log2) _
    (fun x => Nat.min_eq_right (Nat.log2_le_self _))
  apply Num.loop (v:=fun x j => Min.min j (f x).log2) p ((Num.const 0).eq (by simp))
    p.size (fun x j h => Nat.le_trans (Nat.min_le_left ..) h)
  intro Y G r j e _ a b
  apply ((a.succ.twoPow.le (p.lift e).binary).choose b.succ b).eq
  intro y
  simp [← Nat.le_log2 (Nat.ne_of_gt (l (r y)))]
  split <;> omega

def digitsFor (r : Nat) := r.log2+1
def markCode (r : Nat) (t : Mark) : Word := t.prime::digits (digitsFor r) t.bit
def clauseCode (a : CNF) (c : Nat) := fields 3 (fun i => markCode a.r (a.lit c i))
def payload (a : CNF) := fields a.m (clauseCode a)
def formulaCode (a : CNF) := header a.r ++ (header a.m ++ payload a)
def markSize (r : Nat) := digitsFor r+1

theorem Num.digitWidth (p : Num E f) (l : ∀ x, 0<f x) : Num E (fun x => digitsFor (f x)) :=
  (p.log l).succ

@[simp] theorem markLength (t : Mark) (n : Nat) : (markCode n t).length = markSize n := by
  simp [markCode,markSize]

@[simp] theorem clauseLength (a : CNF) (c : Nat) : (clauseCode a c).length = 3*markSize a.r :=
  fields_length (fun _ _ => markLength ..)

@[simp] theorem payloadLength (a : CNF) : (payload a).length = a.m*(3*markSize a.r) :=
  fields_length (fun _ _ => clauseLength ..)

theorem formula_length (a : CNF) :
    (formulaCode a).length = a.r+1+(a.m+1+a.m*(3*(a.r.log2+2))) := by
  simp [formulaCode,markSize,digitsFor]

theorem lit_fit {a : CNF} (c : j < a.m) (d : i < 3) :
    (a.lit j i).bit < 2^digitsFor a.r :=
  Nat.lt_trans (a.bound _ c _ d) (Nat.lt_log2_self (n:=a.r))

def Visible (E : Env X) (t : X → Mark) := Num E (fun x => (t x).bit) ∧ Bit E (fun x => (t x).prime)

structure Formula (E : Env X) (a : X → CNF) : Prop where
  vars : Num E (fun x => (a x).r)
  rows : Num E (fun x => (a x).m)
  get : ∀ {Y : Type} {G : Env Y} {r : Y → X} {c i : Y → Nat},
    Ext E G r → Num G c → Num G i → (∀ y, c y < (a (r y)).m) → (∀ y, i y<3) →
    Visible G (fun y => (a (r y)).lit (c y) (i y))

theorem Formula.lift (h : Formula E α) (e : Ext E G r) : Formula G (fun y => α (r y)) :=
  ⟨h.vars.lift e,h.rows.lift e,fun z => h.get (e.join z)⟩

theorem Formula.width (h : Formula E α) : Num E (fun x => digitsFor (α x).r) :=
  h.vars.digitWidth (fun x => (α x).vars)

theorem Formula.write (h : Formula E α) : Calc E (fun x => formulaCode (α x)) := by
  apply h.vars.header.append
  apply h.rows.header.append
  apply h.rows.fields (q:=fun x => clauseCode (α x)) ((Num.const 3).mul h.width.succ)
    (fun _ _ _ => clauseLength ..)
  intro Y G r c l hc a
  apply (Num.const (E:=G) 3).fields
    (q:=fun y i => markCode (α (r y)).r ((α (r y)).lit (c y) i))
    (h.width.lift l).succ (fun _ _ _ => markLength ..)
  intro Z F t i e hi b
  have d := h.get (l.join e) (a.lift e) b (fun z => hc (t z)) hi
  exact d.2.cons (d.1.binary.fixed (h.width.lift (l.join e))
    (fun z => lit_fit (hc (t z)) (hi z)))

theorem read_header (p : Calc E (fun x => header (f x) ++ u x)) :
    Num E f ∧ Calc E u := by
  have g := p.front.eq (g:=f) (fun x => front_read ..)
  refine ⟨g,(p.drop g.succ).eq ?_⟩
  intro x
  rw [← header_length (f x), List.drop_left]

theorem read_formula (p : Calc E (fun x => formulaCode (α x))) : Formula E α := by
  obtain ⟨a,b⟩ := read_header (f:=fun x => (α x).r)
    (u:=fun x => header (α x).m ++ payload (α x)) p
  obtain ⟨c,z⟩ := read_header (f:=fun x => (α x).m) (u:=fun x => payload (α x)) b
  refine ⟨a,c,?_⟩
  intro Y G r j i l d t m n
  have w := (a.digitWidth (fun x => (α x).vars)).succ.lift l
  have q : Calc G (fun y => clauseCode (α (r y)) (j y)) :=
    ((z.lift l).field d ((Num.const 3).mul w)).eq (fun y =>
      field_read (q:=clauseCode (α (r y))) (fun _ _ => clauseLength ..) (m y))
  have v : Calc G (fun y => markCode (α (r y)).r ((α (r y)).lit (j y) (i y))) :=
    (q.field t w).eq (fun y => field_read
      (q:=fun i => markCode (α (r y)).r ((α (r y)).lit (j y) i))
      (fun _ _ => markLength ..) (n y))
  refine ⟨(a.lift l).recover (v.tail.val.eq (g:=fun y => ((α (r y)).lit (j y) (i y)).bit)
    (fun y => val_digits (lit_fit (m y) (n y)))) (fun y =>
      Nat.le_of_lt ((α (r y)).bound _ (m y) _ (n y))),v.head false⟩

end Uniform
