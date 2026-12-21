import NandUniform

/-! Sequential Boolean cells. A cell sees primary inputs and earlier
cells. Its local formula is compiled into a constant number of NAND
gates, with an input-independent formula shape. -/
namespace Uniform
open Counting
variable {X Y Z : Type} {μ : X → Nat} {f g h : X → Nat} {m n k i j : Nat}
variable {E : Env X} {G : Env Y} {F : Env Z} {r : Y → X}
variable {u v w : X → Word} {x : X} {s : Bank}
variable {a b : X → Bool}
open Wiring.Rows
variable {A B : Type} {enc : A → Word} {src : B → Word} {r₁ r₂ : A → Nat}
open Wiring.Rows.Circuit
variable {d e l o : Nat} {R S : Nat → Nat × Nat} {ξ : Bits}
namespace Layout

structure Sheet where
  vars : Word → Nat
  cells : Word → Nat
  val : Word → Nat → Bits → Bool
  live : ∀ x, 0 < vars x
  count : ∀ x, 0 < cells x
  args : Unary id vars
  size : Unary id cells

structure Site (S : Sheet) where
  word : Word
  pos : Nat
  bound : pos<S.cells word

variable {S : Sheet}

structure At (E : Env X) (z : X → Site S) : Prop where
  word : Calc E (fun x => (z x).word)
  pos : Num E (fun x => (z x).pos)

variable {z : X → Site S}
theorem At.lift (a : At E z) (b : Ext E G r) : At G (fun y => z (r y)) :=
  ⟨a.word.lift b,a.pos.lift b⟩

theorem At.vars (a : At E z) : Num E (fun x => S.vars (z x).word) :=
  S.args (x:=fun x => (z x).word) a.word

theorem At.cells (a : At E z) : Num E (fun x => S.cells (z x).word) :=
  S.size (x:=fun x => (z x).word) a.word

def Name (f : Site S → Nat) :=
  ∀ {X : Type} {E : Env X} {z : X → Site S}, At E z → Num E (fun x => f (z x))

def Flag (f : Site S → Bool) :=
  ∀ {X : Type} {E : Env X} {z : X → Site S}, At E z → Bit E (fun x => f (z x))

def source (p : Site S) (v : Bits) (j : Nat) :=
  if j < S.vars p.word then v j else S.val p.word (j-S.vars p.word) v

def base (d : Nat) (p : Site S) := S.vars p.word+p.pos*d

def link (d : Nat) (p : Site S) (j : Nat) :=
  if j < S.vars p.word then j else S.vars p.word+(j-S.vars p.word+1)*d-1

theorem link_before {point : Site S} (a : j < S.vars point.word+point.pos) (_h : 0<d) :
    link d point j < base d point := by
  unfold link base
  split
  · omega
  have m := Nat.mul_le_mul_right d (show j-S.vars point.word+1 ≤ point.pos by omega)
  have := S.live point.word
  omega

theorem At.base (q : At E z) (d : Nat) : Num E (fun x => base d (z x)) :=
  q.vars.add (q.pos.mul (.const d))

theorem At.link (q : At E z) (d : Nat) (p : Num E f) :
    Num E (fun x => link d (z x) (f x)) := by
  apply ((p.lt q.vars).choose p (q.vars.add (((p.sub q.vars).succ).mul (.const d))).pred).eq
  intro x; simp [Layout.link]

def matchAt (p : Site S) (d : Nat) (v w : Bits) :=
  ∀ j, j<S.vars p.word+p.pos → w (link d p j)=source p v j

abbrev Signal (S : Sheet) := Site S → Bits → Bool

structure Block (S : Sheet) (k : Nat) (c : Signal S) (d offset : Nat)
    (R : Site S → Gates) : Prop where
  legal : ∀ p, Earlier (R p) (base d p+offset) k
  uniform : ∀ {X : Type} {E : Env X} {z : X → Site S}, At E z →
    Regular E (fun _ => k) (fun x => R (z x))
  result : ∀ p v w, matchAt p d v w →
    run (R p) (base d p+offset) w k (base d p+offset+k-1) = c p v

def Built (c : Signal S) :=
  ∃ k, 0<k ∧ ∀ d, 0<d → ∀ offset, ∃ R, Block S k c d offset R

theorem Built.eq {c f : Signal S} (s : Built c) (h : ∀ p v, c p v=f p v) :
    Built f := funext (fun p => funext (h p)) ▸ s

def readGates (j : Site S → Nat) (d l : Nat) (p : Site S) (i : Nat) :=
  let a := if i=0 then link d p (j p) else base d p+l
  (a,a)

theorem wire {j : Site S → Nat} (fast : Name j)
    (a : ∀ p, j p < S.vars p.word+p.pos) :
    Built (fun p v => source p v (j p)) := by
  refine ⟨2,by decide,fun d h l => ⟨readGates j d l,?_,?_,?_⟩⟩
  · intro p i b
    have t := link_before (a p) h
    unfold readGates;dsimp;split <;> omega
  · intro X E z p
    refine ⟨?_⟩
    intro Y G r i e g _
    have u := p.lift e
    have t := g.zeroTest.choose (u.link d (fast u)) ((u.base d).add (.const l))
    exact ⟨t.eq (by intro x; simp [readGates]),t.eq (by intro x;simp [readGates])⟩
  intro p v w r
  simp [run,readGates,put,output,r _ (a p)]

end Layout
end Uniform
