import RowsBranches

/-! Generator input. One query is a piece of syntax, with the answer
bound once. No oracle for satisfiability is used by the postprocessor.
Mask reads count calls to the three-slot mask, not tape operations. -/
open Lean.Grind Std RN Margin
namespace Wiring.Rows.TwoPillars
open Branch Branch.Tree
variable {F : Type} [LE F] [LT F] [IsLinearOrder F] [LawfulOrderLT F] [Field F] [OrderedRing F]

def product (p : Mask) : Nat → Nat × Nat
  | 0 => (1,0)
  | r+1 =>
    let (v,n) := product p r
    (v * ((p r false).toNat + (p r true).toNat),n+2)

theorem product_ok (p : Mask) (r : Nat) :
    product p r = (choices p r, 2*r) ∧ choices p r ≤ 2^r := by
  induction r with
  | zero => exact ⟨rfl,Nat.le_refl _⟩
  | succ r ih =>
    rw [product,ih.1,choices,Nat.pow_succ,Nat.mul_succ]
    refine ⟨rfl,Nat.mul_le_mul ih.2 ?_⟩
    cases p r false <;> cases p r true <;> decide

def scan (A : CNF) : Nat → Nat × Nat
  | 0 => (0,0)
  | c+1 =>
    let (v,n) := scan A c
    let (w,k) := product (A.mask c) A.r
    (v+w,n+k)

theorem scan_ok (A : CNF) (c : Nat) :
    scan A c = (total c (fun i => choices (A.mask i) A.r), c*(2*A.r)) ∧
    (scan A c).1 ≤ c*2^A.r := by
  induction c with
  | zero => simp [scan]
  | succ c ih =>
    rw [scan,ih.1,(product_ok _ _).1,total_succ,Nat.succ_mul c,Nat.succ_mul c]
    exact ⟨rfl,Nat.add_le_add (by simpa only [ih.1] using ih.2 : (total c (fun i => choices (A.mask i) A.r)) ≤ _)
      (product_ok _ _).2⟩

structure Query where
  arg : CNF
  post : Nat → Nat

def Query.eval (q : Query) (oracle : CNF → Nat) := q.post (oracle q.arg)

def request (A : CNF) : Query :=
  ⟨A,fun k => 2+(scan A A.m).1+k-(2^A.r+(decide (0<k)).toNat)⟩

theorem eval_eq (A : CNF) (oracle : CNF → Nat) :
    (request A).eval oracle = CNF.num 2 (2^A.r) A.offset (oracle A) := by
  simp [Query.eval,request,(scan_ok A A.m).1,CNF.num,CNF.offset]

theorem size (A : CNF) :
    A.K ≤ 2^A.r ∧ 2+A.offset+A.K < 2^(A.r+A.m+3) := by
  have sat : A.K ≤ 2^A.r := by
    rw [CNF.K,count,← gray_weight]
    have t := total_le (n:=2^A.r) (w:=1) (h:=fun j => (A.sat (gray j)).toNat)
      (fun j _ => by cases A.sat (gray j) <;> decide)
    simpa using t
  have d : A.offset ≤ A.m*2^A.r := total_le (fun i _ => (product_ok (A.mask i) _).2)
  have a : 0 < 2^A.r := Nat.pow_pos (by decide)
  have b := Nat.mul_le_mul_right (2^A.r) (Nat.lt_two_pow_self (n:=A.m) : A.m+1 ≤ 2^A.m)
  rw [Nat.succ_mul,Nat.mul_comm (2^A.m)] at b
  have e : 0 < 2^A.r * 2^A.m := Nat.mul_pos a (Nat.pow_pos (by decide))
  rw [Nat.pow_add,Nat.pow_add]
  exact ⟨sat,by omega⟩

/-- Both tracks and every admissible generator precision. -/
theorem one_query (complete : CompleteD F) (A : CNF) (σ : Bool) (p : Nat)
    (l : A.r+10 ≤ p) (h : 128*(6*A.m) ≤ 2^p) :
    let q := request A
    let cost := scan A A.m
    Answer F (A.serial 2 (by decide) p l h) σ (q.eval CNF.K) ∧
    q.eval (fun X => ways (Branch.models X)) = q.eval CNF.K ∧
    depth (Branch.models q.arg) ≤ A.r + 3*A.m ∧ cost.2 = A.m*(2*A.r) ∧
    cost.1 ≤ A.m*2^A.r ∧ 2+cost.1+A.K < 2^(A.r+A.m+3) := by
  dsimp only
  refine ⟨by rw [eval_eq]; exact A.serial_geometry complete σ 2 p _ l h,
    congrArg (request A).post (models_ok A).1,(models_ok A).2,
    by rw [(scan_ok _ _).1],(scan_ok _ _).2,?_⟩
  rw [(scan_ok _ _).1]
  exact (size A).2

/-- The forward and backward single queries compose to the identity,
including zero models and one model. -/
theorem round_trip (complete : CompleteD F) (A : CNF) (σ : Bool) :
    let c := (request A.dummy).eval CNF.K
    Answer F A.query σ c ∧ A.recover c = A.K := by
  have g : Answer F A.query σ ((request A.dummy).eval CNF.K) := by
    rw [eval_eq]
    exact A.dummy.serial_geometry complete σ 2 _ (by decide)
      (precision_ok A.dummy.r 3 A.dummy.m).1 (precision_ok A.dummy.r 3 A.dummy.m).2.1
  exact ⟨g,A.single_query complete g⟩

/-- A difference of two accepting-path counts for the two-pillar
answer is enough. No nonnegative tree for the answer is required. -/
def Signed (F : Type) [LE F] [LT F] [IsLinearOrder F] [LawfulOrderLT F] [Field F] [OrderedRing F] (A : CNF) (σ : Bool) (u v : Tree) :=
  ∃ n, Answer F (A.chain 2 (by decide)) σ n ∧ (ways u : Int) - ways v = n

theorem signed_gap (complete : CompleteD F) (A : CNF) (σ : Bool) (u v : Tree)
    (counter : Signed F A σ u v) :
    let t := split (Branch.positive A) v
    let w := negative A u
    (ways t : Int) - ways w = (decide (0 < A.K)).toNat ∧
    depth t ≤ max (A.r + 3*A.m + 3) (depth v) + 1 ∧
    depth w ≤ max A.r (depth u) + 1 := by
  obtain ⟨c,ok,eq⟩ := counter
  have g := A.characteristic complete ok
  have := (models_ok A).2; have := (misses_ok A).2; have := (all_ok A).2
  have := A.nonempty
  simp only [Branch.positive,negative,ways,depth,(misses_ok A).1,(models_ok A).1,(all_ok A).1,
    Bool.toNat_true]
  omega

theorem signed_circuit (complete : CompleteD F) {r n : Nat} (N : Circuit.Net r n)
    (o : Fin n) (σ : Bool) (u v : Tree) (counter : Signed F (Circuit.formula N o) σ u v) :
    let A := Circuit.formula N o
    (ways (split (Branch.positive A) v) : Int) - ways (negative A u) =
      (decide (0 < Circuit.accepted N o)).toNat ∧
    depth (split (Branch.positive A) v) ≤ max (10*n+6) (depth v) + 1 ∧
    depth (negative A u) ≤ max n (depth u) + 1 := by
  obtain ⟨eq,b,c⟩ := signed_gap complete _ σ u v counter
  rw [Circuit.parsimonious] at eq
  have := Circuit.table_size N
  refine ⟨eq,?_,c⟩
  simp only [Circuit.formula] at b ⊢
  omega

/-- An abstract difference class and the resulting SPP implication.
The uniform model of the class and the reduction are parameters. -/
def Difference {X : Type} (sharp : (X → Nat) → Prop) (f : X → Nat) :=
  ∃ u v, sharp u ∧ sharp v ∧ ∀ x, (u x : Int) - v x = f x

theorem gap_barrier (complete : CompleteD F) {X : Type} (σ : Bool)
    (sharp : (X → Nat) → Prop)
    (plus : ∀ u v, sharp u → sharp v → sharp (fun x => u x + v x))
    (L : X → Prop) (R : X → CNF) (reduces : ∀ x, L x ↔ 0 < (R x).K)
    (sat : sharp (fun x => (R x).K))
    (off : sharp (fun x => 2 + (R x).offset))
    (sizeN : sharp (fun x => 2^(R x).r))
    (counter : X → Nat) (correct : ∀ x, Answer F ((R x).chain 2 (by decide)) σ (counter x))
    (member : Difference sharp counter) : SmallGap sharp L := by
  obtain ⟨u,v,hu,hv,g⟩ := member
  refine ⟨_,_,plus _ _ (plus _ _ off sat) hv,plus _ _ sizeN hu,?_⟩
  intro x
  have := g x
  have h := (R x).serial_identity complete (correct x)
  rw [reduces]
  by_cases p : 0 < (R x).K <;> simp [p] at h ⊢ <;> omega

end Wiring.Rows.TwoPillars
