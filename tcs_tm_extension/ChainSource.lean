import ChainCount

/-! Standard two-pillar generator, with the paper's lower bound on
the fraction count. Here I+2=6m. Positions use the existing clipped
guard construction. The binary terminal field is fixed at two. -/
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

def binary (n : Nat) := digits (digitsFor n) n

@[simp] theorem binary_ok (n : Nat) : val (binary n) = n := val_digits Nat.lt_log2_self

theorem Binary.log (p : Binary E f) : Num E (fun x => (f x).log2) := by
  obtain ⟨n,q,b⟩ := p.fits
  have l : ∀ x, (f x).log2 ≤ n x := by
    intro x
    by_cases e : f x=0
    · simp [e]
    have t := Nat.log2_self_le e
    by_cases v : n x ≤ (f x).log2
    · have := Nat.pow_le_pow_right (by decide : 0<2) v
      have := b x;omega
    omega
  apply Num.eq (f:=fun x => min (n x) (f x).log2) _ (fun x => Nat.min_eq_right (l x))
  apply Num.loop (v:=fun x j => min j (f x).log2) q ((Num.const 0).eq (by simp))
    q.size (fun x j h => Nat.le_trans (Nat.min_le_left ..) h)
  intro Y G r j e _ a t
  apply ((a.succ.twoPow.le (p.lift e)).choose t.succ t).eq
  intro y
  by_cases z : f (r y)=0
  · simp [z]
  simp [← Nat.le_log2 z]
  split <;> omega

theorem Binary.write (p : Binary E f) : Calc E (fun x => binary (f x)) :=
  p.fixed p.log.succ (fun _ => Nat.lt_log2_self)

theorem Numeric.machine (p : Numeric enc r₁) : Computes enc (fun x => binary (r₁ x)) := by
  apply Fast.machine; intro Y G x h
  exact (p (x:=x) h).write

structure Chain where
  a : CNF
  frac : Nat
  scale : precision a.r 3 a.m ≤ frac

theorem scale_iff (a : CNF) (d : Nat) :
    precision a.r 3 a.m ≤ d ↔ a.r+10 ≤ d ∧ 6*a.m ≤ 2^(d-(a.r+10)) := by
  have m := a.nonempty
  have e : (6*a.m-1).log2 < d-(a.r+10) ↔ 6*a.m-1 < 2^(d-(a.r+10)) := by
    rw [← Nat.not_le,← Nat.not_le (a:=2^_),Nat.le_log2 (by omega : 6*a.m-1≠0)]
  unfold precision
  rw [show 2*3=6 from rfl];omega

def tight (a : CNF) : Chain := ⟨a,precision a.r 3 a.m,Nat.le_refl _⟩

theorem Chain.low (z : Chain) : z.a.r+10 ≤ z.frac :=
  Nat.le_trans (precision_ok z.a.r 3 z.a.m).1 z.scale

theorem Chain.high (z : Chain) : 128*(6*z.a.m) ≤ 2^z.frac :=
  Nat.le_trans (precision_ok z.a.r 3 z.a.m).2.1 (Nat.pow_le_pow_right (by decide) z.scale)

def Chain.spec (z : Chain) := z.a.serial 2 (by decide) z.frac z.low z.high
def chainCode (z : Chain) := [false,true] ++ (header z.frac ++ formulaCode z.a)

theorem tight_spec (a : CNF) : (tight a).spec = a.chain 2 (by decide) := rfl

theorem Formula.dummy (p : Formula E α) : Formula E (fun x => (α x).dummy) :=
  ⟨p.vars.succ,p.rows,fun e => p.get e⟩

theorem Formula.prec (p : Formula E α) : Num E (fun x => precision (α x).r 3 (α x).m) :=
  (p.vars.add (.const 10)).add
    ((((Num.const 6).mul p.rows).pred.log (by intro x;have := (α x).nonempty;omega)).succ)

theorem Formula.tight (p : Formula E α) : Calc E (fun x => chainCode (Uniform.tight (α x))) :=
  (Calc.const [false,true]).append (p.prec.header.append p.write)

theorem read_chain {z : X → Chain} (p : Calc E (fun x => chainCode (z x))) :
    Num E (fun x => (z x).frac) ∧ Formula E (fun x => (z x).a) := by
  have d : Calc E (fun x => header (z x).frac ++ formulaCode (z x).a) := p.tail.tail
  obtain ⟨a,b⟩ := read_header (f:=fun x => (z x).frac) (u:=fun x => formulaCode (z x).a) d
  exact ⟨a,read_formula b⟩

theorem to_chain : Fast formulaCode (fun x => chainCode (tight x)) := by
  intro Y G x h; exact (read_formula (α:=x) h).tight

theorem to_dummy : Fast formulaCode (fun x => chainCode (tight x.dummy)) := by
  intro Y G x h; exact (read_formula (α:=x) h).dummy.tight

end Uniform
