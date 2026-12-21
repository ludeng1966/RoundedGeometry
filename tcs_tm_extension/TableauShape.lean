import NandFlatten

/-! A polynomial tableau for arbitrary clocked binary-stack verifiers.
Each row stores the control in one-hot form and a present/data pair
at each stack position. A halted control has no active instruction.
The final cell also checks the one extra input bit. -/
namespace Uniform
open Counting
variable {X Y Z : Type} {μ : X → Nat} {f g h : X → Nat} {m n k i j : Nat}
variable {E : Env X} {G : Env Y} {F : Env Z} {r : Y → X}
variable {u v w : X → Word} {x : X} {s : Bank}
variable {a b : X → Bool}
open Wiring.Rows
variable {A B : Type} {enc : A → Word} {src : B → Word} {r₁ r₂ : A → Nat}
namespace Tableau
open Layout

def port : Inst → Nat
  | .test t _ _ => t.i
  | .move (.pop i) _ | .move (.push i _) _ => i
  | .move .skip _ => 0

def tapes (p : Machine) := 3+(p.map port).sum

theorem tape_bound {p : Machine} {a : Inst} (h : a ∈ p) : port a < tapes p := by
  induction p with
  | nil => simp at h
  | cons b p ih =>
    simp only [List.mem_cons] at h
    simp only [tapes,List.map_cons,List.sum_cons] at *
    rcases h with rfl|h
    · omega
    have := ih h;omega

structure Ver where
  code : Machine
  guess : Nat → Nat
  time : Nat → Nat
  gv : Poly guess
  tv : Poly time

namespace Ver
variable (M : Ver)

def vars (x : Word) := M.guess x.length+1
def height (x : Word) := x.length+M.guess x.length+M.time x.length+1
def width (x : Word) := M.code.length+tapes M.code*2*M.height x
def cells (x : Word) := (M.time x.length+1)*M.width x+1
def init (x : Word) (v : Bits) : Conf := (0,inputs x (pack (M.guess x.length) v))
def atRow (x : Word) (v : Bits) (j : Nat) : Conf := steps M.code j (M.init x v)
def col (x : Word) (i : Nat) := i%M.width x
def timeAt (x : Word) (i : Nat) := i/M.width x
def lane (x : Word) (i : Nat) := (i-M.code.length)/M.height x
def stack (x : Word) (i : Nat) := M.lane x i / 2
def data (x : Word) (i : Nat) := decide (M.lane x i % 2=1)
def index (x : Word) (i : Nat) := (i-M.code.length)%M.height x
def address (x : Word) (i j : Nat) (b : Bool) := M.code.length+(i*2+b.toNat)*M.height x+j

def symbol (w : Option Bool) (b : Bool) := if b then w.getD false else w.isSome
def see (s : Bank) (a j : Nat) (b : Bool) := symbol (s a)[j]? b

def row (x : Word) (c : Conf) (i : Nat) :=
  if i<M.code.length then decide (c.1=i)
  else see c.2 (M.stack x i) (M.index x i) (M.data x i)

def entry (x : Word) (i : Nat) (v : Bits) :=
  if i+1=M.cells x then
    v (M.guess x.length) && see (M.atRow x v (M.time x.length)).2 2 0 true
  else M.row x (M.atRow x v (M.timeAt x i)) (M.col x i)

theorem height_pos (x : Word) : 0<M.height x := Nat.succ_pos _

theorem width_pos (x : Word) : 0<M.width x := by
  have a : 0<tapes M.code*2 := by unfold tapes;omega
  exact Nat.lt_of_lt_of_le (Nat.mul_pos a (M.height_pos x)) (Nat.le_add_left ..)

theorem height_fast (p : Calc E u) : Num E (fun x => M.height (u x)) :=
  ((p.length.add (p.length.poly M.gv)).add (p.length.poly M.tv)).succ

theorem width_fast (p : Calc E u) : Num E (fun x => M.width (u x)) :=
  (Num.const _).add ((Num.const _).mul (M.height_fast p))

def sheet : Sheet where
  vars := M.vars
  cells := M.cells
  val := M.entry
  live := fun _ => Nat.succ_pos _
  count := fun _ => Nat.succ_pos _
  args := by
    intro Y G x h
    exact (h.length.poly M.gv).succ
  size := by
    intro Y G x h
    exact ((h.length.poly M.tv).succ.mul (M.width_fast h)).succ

theorem address_ok (x : Word) (a j : Nat) (b : Bool) (ha : a<tapes M.code)
    (hj : j<M.height x) :
    M.address x a j b < M.width x ∧ M.code.length≤M.address x a j b ∧
    M.stack x (M.address x a j b)=a ∧ M.index x (M.address x a j b)=j ∧
    M.data x (M.address x a j b)=b := by
  have u := Nat.mul_le_mul_right (M.height x) (show a*2+b.toNat+1≤tapes M.code*2 by
    cases b <;> simp <;> omega)
  rw [Nat.succ_mul] at u
  obtain ⟨q,r⟩ := index_div (M.height_pos x) hj (a*2+b.toNat)
  simp only [stack,index,data,lane,address,width,Nat.add_assoc,Nat.add_sub_cancel_left,q,r]
  cases b <;> simp at * <;> omega

theorem stack_bound {x : Word} {i : Nat} (l : i<M.width x) : M.stack x i<tapes M.code := by
  unfold stack lane
  have u : 0 < tapes M.code*2*M.height x :=
    Nat.mul_pos (by unfold tapes;omega) (M.height_pos x)
  unfold width at l
  have z := (Nat.div_lt_iff_lt_mul (M.height_pos x)).mpr
    (show i-M.code.length<tapes M.code*2*M.height x by omega)
  omega

theorem index_bound (x : Word) (i : Nat) : M.index x i<M.height x :=
  Nat.mod_lt _ (M.height_pos x)

end Ver
end Tableau
end Uniform
