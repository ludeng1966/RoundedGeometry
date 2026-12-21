import ChainCodec
import SignedRows

/-! Polynomial-time verifier and deterministic binary offset. Each of
the three positions is tested, even when they name the same variable. -/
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

def expand (w : Word) : Bits := fun i => w[i]?.getD true

theorem expand_pack {v : Bits} (h : v ∈ cube n) : expand (pack n v) = v := by
  funext i
  by_cases l : i<n
  · simp [expand,pack_entry l]
  have t := (cube_mem n v).mp h i (by omega)
  simp [expand,List.getElem?_eq_none (by simp;omega : (pack n v).length≤i),t]

theorem Formula.sat (p : Formula E α) (w' : Calc E w) :
    Bit E (fun x => (α x).sat (expand (w x))) := by
  apply p.rows.all (p:=fun x c => (α x).clause c (expand (w x)))
  intro Y G r j l h a
  apply (Num.const (E:=G) 3).any
    (p:=fun y i => CNF.holds (expand (w (r y))) ((α (r y)).lit (j y) i))
  intro Z F t i g b d
  have v := p.get (l.join g) (a.lift g) d (fun z => h (t z)) b
  exact (((w'.lift (l.join g)).get v.1 true).beq v.2)

theorem count_models (a : CNF) : tally a.r (fun w => a.sat (expand w)) = a.K := by
  unfold tally CNF.K count weight
  apply congrArg List.sum
  apply List.map_congr_left
  intro v h
  simp only [expand_pack h]

theorem Formula.mask (p : Formula E α) (c : Num E f) (v : Num E g)
    (l : ∀ x, f x < (α x).m) (d : Bool) :
    Bit E (fun x => (α x).mask (f x) (g x) d) := by
  apply (Num.const (E:=E) 3).all (p:=fun x i =>
    decide (((α x).lit (f x) i).bit = g x → d ≠ ((α x).lit (f x) i).prime))
  intro Y G r j e k a
  have q := p.get e (c.lift e) a (fun y => l (r y)) k
  apply (((q.1.same (v.lift e)).and ((Bit.const d).beq q.2)).not).eq
  intro y
  apply Bool.eq_iff_iff.mpr; simp

theorem Formula.choices (p : Formula E α) (c : Num E f)
    (l : ∀ x, f x < (α x).m) :
    Binary E (fun x => Wiring.Rows.choices ((α x).mask (f x)) (α x).r) := by
  apply Binary.loop (v:=fun x => Wiring.Rows.choices ((α x).mask (f x)))
    p.vars (.const 1) p.vars.succ
  · intro x j h
    apply Nat.lt_of_le_of_lt (TwoPillars.product_ok _ j).2
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  intro Y G r j e _ a z
  have b := (p.lift e).mask (c.lift e) a (fun y => l (r y)) false
  have d := (p.lift e).mask (c.lift e) a (fun y => l (r y)) true
  apply (b.bin (d.bin z.double z) (d.bin z (.const 0))).eq
  intro y
  rw [Wiring.Rows.choices]
  cases (α (r y)).mask (f (r y)) (j y) false <;>
    cases (α (r y)).mask (f (r y)) (j y) true <;> simp <;> omega

theorem Formula.offset (p : Formula E α) :
    Binary E (fun x => (α x).offset) := by
  apply Binary.loop (v:=fun x j => total j (fun i => Wiring.Rows.choices ((α x).mask i) (α x).r))
    p.rows (.const 0) (p.rows.add p.vars)
  · intro x j h
    have t := (TwoPillars.scan_ok (α x) j).2
    rw [(TwoPillars.scan_ok _ _).1] at t
    apply Nat.lt_of_le_of_lt t
    rw [Nat.pow_add]
    exact Nat.mul_lt_mul_of_pos_right (Nat.lt_of_le_of_lt h Nat.lt_two_pow_self)
      (Nat.pow_pos (by decide))
  intro Y G r j e h a z
  exact (z.add ((p.lift e).choices a h)).eq (by intro y; rw [total_succ])

theorem cnf_counts : Counts formulaCode CNF.K := by
  refine ⟨CNF.r,fun x w => x.sat (expand w),?_,?_,count_models⟩
  · intro Y G x h
    exact (read_formula (α:=x) h).vars
  intro Y G x w h a _
  exact (read_formula (α:=x) h).sat a

theorem offset_time : Numeric formulaCode CNF.offset := by
  intro Y G x h; exact (read_formula (α:=x) h).offset

end Uniform
