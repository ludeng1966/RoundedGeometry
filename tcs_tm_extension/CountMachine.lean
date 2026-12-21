import TapeLogic
import RowsCircuit

/-! Standard fixed-witness counting by deterministic finite control
with binary stacks. The input is on stack 0, the witness on stack 1,
and the first bit of stack 2 is the result after a polynomial clock.
The witness and time polynomials below refer to the actual input bit length. -/
namespace Uniform
open Counting
variable {X Y Z : Type} {μ : X → Nat} {f g h : X → Nat} {m n k i j : Nat}
variable {E : Env X} {G : Env Y} {F : Env Z} {r : Y → X}
variable {u v w : X → Word} {x : X} {s : Bank}
variable {a b : X → Bool}
open Wiring.Rows
variable {A B : Type} {enc : A → Word} {src : B → Word} {r₁ r₂ : A → Nat}

def pack (n : Nat) (v : Bits) : Word := (List.range n).map v

@[simp] theorem pack_length (n : Nat) (v : Bits) : (pack n v).length=n := by simp [pack]

theorem pack_entry {i n : Nat} (a : i<n) (v : Bits) : (pack n v)[i]? = some (v i) := by
  rw [List.getElem?_eq_getElem (by simpa using a)]
  simp [pack]

theorem pack_more (n : Nat) (b : Bool) (v : Bits) :
    pack (n+1) (put n b v) = pack n v ++ [b] := by
  have h : (List.range n).map (put n b v) = (List.range n).map v := by
    apply List.map_congr_left
    intro i m
    rw [List.mem_range] at m
    simp [put,show i≠n by omega]
  simp [pack,List.range_succ,h,put]

def inputs (x w : Word) : Bank := fun i => if i=0 then x else if i=1 then w else []

def readOut (p : Machine) (n : Nat) (x w : Word) :=
  (steps p n (0,inputs x w)).2 2

def accept (p : Machine) (n : Nat) (x w : Word) : Bool :=
  (readOut p n x w).headD false

def paths (p : Machine) (q t : Nat → Nat) (x : Word) :=
  count (q x.length) fun v => accept p (t x.length) x (pack (q x.length) v)

def Sharp (enc : A → Word) (f : A → Nat) :=
  ∃ (p : Machine) (q t : Nat → Nat), Poly q ∧ Poly t ∧ ∀ x, paths p q t (enc x) = f x

def Gap (enc : A → Word) (f : A → Int) :=
  ∃ u v, Sharp enc u ∧ Sharp enc v ∧ ∀ x, (u x : Int) - v x = f x

def NP (L : Word → Prop) := ∃ f, Sharp id f ∧ ∀ x, L x ↔ 0 < f x

def SPP (L : Word → Prop) :=
  ∃ f, Gap id f ∧ ∀ x, (L x → f x = 1) ∧ (¬ L x → f x = 0)

def Computes (enc : A → Word) (out : A → Word) :=
  ∃ (p : Machine) (t : Nat → Nat), Poly t ∧ ∀ x, readOut p (t (enc x).length) (enc x) [] = out x

def Fast (enc : A → Word) (out : A → Word) :=
  ∀ {Y : Type} {G : Env Y} {x : Y → A}, Calc G (fun y => enc (x y)) → Calc G (fun y => out (x y))

def readEnv (f g : X → Word) : Env X :=
  ⟨fun x => (f x).length,2,fun x => inputs (f x) (g x)⟩

theorem read_ready (u v : X → Word) (x : X) :
    Ready (readEnv u v) 2 x (inputs (u x) (v x)) := by
  refine ⟨fun _ _ => rfl,fun i l => ?_⟩
  simp [inputs,show i≠0 by omega,show i≠1 by omega]

theorem read_input (u v : X → Word) : Calc (readEnv u v) u :=
  Calc.input (i:=0) (by simp [readEnv]) (.base _) (by intro x;rfl)

theorem read_other (u v : X → Word) (h : Small (fun x => (u x).length) (fun x => (v x).length)) :
    Calc (readEnv u v) v :=
  Calc.input (i:=1) (by simp [readEnv]) h (by intro x;rfl)

theorem Calc.compile (p : Calc (readEnv u v) w) :
    ∃ (c : Machine) (t : Nat → Nat), Poly t ∧
    ∀ x, readOut c (t (u x).length) (u x) (v x) = w x := by
  obtain ⟨c,t,h,z⟩ := p 2 (Nat.le_refl _)
  refine ⟨c.machine,t,h,fun x => ?_⟩
  have a := (z x _ (read_ready u v x)).compile
  change steps c.machine (t (u x).length) _ = _ at a
  rw [readOut,a]
  rfl

theorem Fast.machine {out : A → Word} (p : Fast enc out) : Computes enc out :=
  Calc.compile (p (x:=id) (read_input enc (fun _ => [])))

theorem Fast.small {out : A → Word} (p : Fast enc out) :
    Small (fun x => (enc x).length) (fun x => (out x).length) :=
  (p (x:=id) (read_input enc (fun _ => []))).size

theorem Fast.comp {out : A → Word} {g : B → A} (p : Fast enc out)
    (d : Fast src (fun y => enc (g y))) : Fast src (fun y => out (g y)) := by
  intro Y G x h
  exact p (x:=fun y => g (x y)) (d (x:=x) h)

end Uniform
