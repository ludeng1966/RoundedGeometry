import RowsMono
open Lean.Grind Std RN Margin
namespace Wiring.Rows
variable {F : Type} [LE F] [LT F] [IsLinearOrder F] [LawfulOrderLT F] [Field F] [OrderedRing F]
variable {f : Spec} {w n : Nat} {σ : Bool}

/-- Lemma 4.2 with the disjoint slice sum taken in the actual clipped set. -/
theorem parallel_geometry (complete : CompleteD F) (a : Parallel f w) (σ : Bool) :
    Answer F f σ (total (N f) (fun j => pieces f (gray j))) := by
  rw [answer_iff complete,parallel_total a,N,gray_weight]

theorem parallel_witnesses (complete : CompleteD F) (a : Parallel f w) (σ : Bool) :
    Answer F f σ (total (2^f.r) (fun j =>
      total (2+f.d*w) (fun i => (accepts f j i).toNat))) := by
  rw [answer_iff complete,witnesses a]

theorem width_one (complete : CompleteD F) (a : Parallel f w) (h : w ≤ 1) (σ : Bool) :
    Answer F f σ (easyParallel f) := by
  have e : Parallel f 1 := ⟨a.1,a.2.1,fun i l => Nat.le_trans (a.2.2 _ l) h⟩
  rw [answer_iff complete,easy_count e]

/-- Theorem 4.3. Both the forward count and the one-query inverse.
K enumerates valuations of the original monotone formula. -/
theorem monotone_query (complete : CompleteD F) (A : Mono) (σ : Bool) :
    Answer F A.rows σ (A.offset + A.K) ∧
    ∀ n, Answer F A.rows σ n → n - A.offset = A.K := by
  rw [answer_iff complete,A.counts]
  refine ⟨rfl,?_⟩
  intro n h; rw [answer_iff complete,A.counts] at h; omega

namespace CNF
variable (A : CNF)

/-- Theorem 5.2 for every permitted input precision, including the
zero- and one-terminal specializations. -/
theorem serial_geometry (complete : CompleteD F) (σ : Bool) (b p : Nat)
    (e : b ≤ 2) (l : A.r+10 ≤ p) (h : 128*(6*A.m) ≤ 2^p) :
    Answer F (A.serial b e p l h) σ (num b (2^A.r) A.offset A.K) := by
  rw [answer_iff complete,counts]

theorem serial_probe (complete : CompleteD F) (σ : Bool) :
    let f := A.chain 2 (by decide)
    ArcD (region F f (words f) σ) (point F f false) (point F f true) ↔ 0 < A.K := by
  dsimp only
  rw [physical_probe complete (show (A.chain 2 (by decide)).b = 2 from rfl),chain,model_eq]

theorem serial_identity (complete : CompleteD F)
    (a : Answer F (A.chain 2 (by decide)) σ n) :
    n + 2^A.r + (decide (0 < A.K)).toNat = 2 + A.offset + A.K := by
  rw [(answer_iff complete _ _ _).mp a]
  exact identity (A:=A) (e:=Nat.le_refl _) (p:=precision A.r 3 A.m)
    (l:=(precision_ok _ _ _).1) (h:=(precision_ok A.r 3 A.m).2.1) rfl

/-- The query depends only on the formula. All subtractions in the
decoder follow the addition of the known slice count. -/
def query := A.dummy.chain 2 (by decide)
def recover (n : Nat) := (n + 2*2^A.r + 1 - (2+2*A.offset)) / 2

theorem single_query (complete : CompleteD F) (a : Answer F A.query σ n) :
    A.recover n = A.K := by
  have h := A.dummy.serial_identity complete a
  rw [double_models,double_offset,show A.dummy.r = A.r+1 from rfl,Nat.pow_succ] at h
  unfold recover
  by_cases z : A.K = 0
  · simp [z] at h; omega
  have e : 0 < 2*A.K := by omega
  simp only [decide_eq_true e,Bool.toNat_true] at h; omega

theorem query_width (c i : Nat) : (A.query.cuts c i).length = 1 := rfl

/-- Corollary 5.4, the integer gap without a truncated subtraction. -/
theorem characteristic (complete : CompleteD F)
    (a : Answer F (A.chain 2 (by decide)) σ n) :
    (2 + (A.offset:Int) + A.K) - ((2^A.r:Nat) + (n:Int)) =
      ((decide (0 < A.K)).toNat:Int) := by
  have := A.serial_identity complete a
  omega

end CNF

/-- Closure interface for the complexity-theoretic implication. The two
summands need not share witnesses. No #P hypothesis is postulated as an axiom. -/
def SmallGap {X : Type} (sharp : (X → Nat) → Prop) (L : X → Prop) :=
  ∃ u v, sharp u ∧ sharp v ∧ ∀ x, (L x → u x = v x+1) ∧ (¬L x → u x = v x)

/-- Parametric SPP implication. Instantiate with any polynomial reduction
to 3-CNF, the standard #P closure rules, and a proposed #P counter on
one fixed track. This does not assert membership for that counter. -/
theorem spp_barrier (complete : CompleteD F) {X : Type} (σ : Bool)
    (sharp : (X → Nat) → Prop)
    (plus : ∀ u v, sharp u → sharp v → sharp (fun x => u x + v x))
    (L : X → Prop) (R : X → CNF) (reduces : ∀ x, L x ↔ 0 < (R x).K)
    (sat : sharp (fun x => (R x).K))
    (off : sharp (fun x => 2 + (R x).offset))
    (size : sharp (fun x => 2^(R x).r))
    (counter : X → Nat) (correct : ∀ x, Answer F ((R x).chain 2 (by decide)) σ (counter x))
    (member : sharp counter) : SmallGap sharp L := by
  refine ⟨_,_,plus _ _ off sat,plus _ _ size member,?_⟩
  intro x
  have h := (R x).serial_identity complete (correct x)
  rw [reduces]
  by_cases p : 0 < (R x).K <;> simp [p] at h ⊢ <;> omega

end Wiring.Rows
