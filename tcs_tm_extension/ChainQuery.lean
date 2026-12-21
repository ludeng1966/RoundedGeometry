import CountMetric

/-! The two directions of the one-query theorem in the explicit
finite-control model. The counter must agree with physical component
counts, on just the chosen track, for each standard generator. -/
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
open Lean.Grind Std RN
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
variable {σ : Bool}

def CorrectChain (K : Type) [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K]
    [Field K] [OrderedRing K] (σ : Bool) (c : Chain → Nat) :=
  ∀ z, Answer K z.spec σ (c z)

def postCount (a : CNF) (k : Nat) := 2+a.offset+k-(2^a.r+(decide (0<k)).toNat)
def chainCount (z : Chain) := postCount z.a z.a.K

theorem count_correct (complete : CompleteD K) (σ : Bool) :
    CorrectChain K σ chainCount := by
  intro z
  have g := z.a.serial_geometry complete σ 2 z.frac (by decide) z.low z.high
  exact g

theorem counter_eq {c : Chain → Nat} (complete : CompleteD K) (h : CorrectChain K σ c) :
    c=chainCount := by
  funext z
  exact ((answer_iff complete _ _ _).mp (h z)).trans
    ((answer_iff complete _ _ _).mp (count_correct complete σ z)).symm

theorem binary_bound (e : n<2^k) : (binary n).length ≤ k+1 := by
  rw [binary,digits_len,digitsFor]
  by_cases h : n=0
  · simp [h]
  exact Nat.succ_le_succ (Nat.le_of_lt (Nat.lt_of_not_ge fun l =>
    Nat.not_le_of_lt e ((Nat.le_log2 h).mp l)))

theorem Formula.post (p : Formula E α) (q : Binary E f) :
    Binary E (fun x => postCount (α x) (f x)) :=
  (((Binary.const 2).add p.offset).add q).sub
    (p.vars.twoPow.add (((Binary.const 0).lt q).int))

theorem Formula.inverse (p : Formula E α) (q : Binary E f) :
    Binary E (fun x => (α x).recover (f x)) :=
  (((q.add p.vars.twoPow.double).add (.const 1)).sub ((Binary.const 2).add p.offset.double)).half

theorem one_query : Reduction chainCode formulaCode CNF.K chainCount := by
  refine ⟨Chain.a,fun z => postCount z.a,?_,?_,?_,fun _ => rfl⟩
  · intro Y G x h; exact (read_chain (z:=x) h).2.write
  · intro Y G x z h p; exact (read_chain (z:=x) h).2.post p
  have u : Unary chainCode (fun z => z.a.r) := by
    intro Y G x h;exact (read_chain (z:=x) h).2.vars
  apply ((u.size.add (.const 1)).add (.const 1)).le
  intro x
  exact binary_bound (Nat.lt_of_le_of_lt (TwoPillars.size x.a).1
    (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)))

theorem reverse_query (complete : CompleteD K) (σ : Bool) :
    Reduction formulaCode chainCode chainCount CNF.K := by
  refine ⟨fun a => tight a.dummy,CNF.recover,@to_dummy,?_,?_,?_⟩
  · intro Y G x z h p; exact (read_formula (α:=x) h).inverse p
  · have r : Unary formulaCode CNF.r := by
      intro Y G x h;exact (read_formula (α:=x) h).vars
    have m : Unary formulaCode CNF.m := by
      intro Y G x h;exact (read_formula (α:=x) h).rows
    apply ((((r.size.add (.const 1)).add m.size).add (.const 3)).add (.const 1)).le
    intro x
    apply binary_bound
    exact Nat.lt_of_le_of_lt (Nat.sub_le ..) (TwoPillars.size x.dummy).2
  intro x
  exact x.single_query complete (count_correct complete σ (tight x.dummy))

theorem uniform_query (complete : CompleteD K) {σ : Bool} {c : Chain → Nat}
    (g : CorrectChain K σ c) :
    Sharp formulaCode CNF.K ∧ Metric chainCode formulaCode CNF.K c ∧
    Metric formulaCode chainCode c CNF.K := by
  rw [counter_eq complete g]
  exact ⟨cnf_counts.sharp,one_query.metric,(reverse_query complete σ).metric⟩

end Uniform
