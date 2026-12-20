import Unified.PromiseReduction

/-!
An explicit source syntax for normalized QBF. The prefix is listed from
the inside out, with true for a universal quantifier. Variable numbers
are zero-based. Every clause stores exactly three signed literals.
Malformed strings will be sent to a fixed no instance.
-/
open Lean.Grind Std
namespace Unified
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
open RN Wiring Wiring.Frame Margin
namespace Rails
variable {f : Formula} {t : Nat} {e : K}

open Pillar
namespace Endpoint
attribute [local instance] Semiring.natCast Ring.intCast
variable {p q : Site} {k l x z : Int} {j : Nat} {v : Port} {b c : Bool}

open Bits
namespace Source

abbrev Lit := Nat × Bool
abbrev Clause := Lit × Lit × Lit
abbrev Syntax3 := List Bool × List Clause

def litCode := pair binary flag
def clauseCode := pair litCode (pair litCode litCode)
def sourceCode := pair (sequence flag) (sequence clauseCode)

def bit (s : Syntax3) (i : Nat) := s.1[i]?.getD false

def entryAt (s : Syntax3) (c i : Nat) : Lit :=
  let z : Lit := (0,false)
  let q := s.2[c]?.getD (z,z,z)
  if i=0 then q.1 else if i=1 then q.2.1 else q.2.2

def scopeCheck (s : Syntax3) : Bool :=
  (List.range s.2.length).all fun c => (List.range 3).all fun i =>
    decide ((entryAt s c i).1 < s.1.length)

def Normal (s : Syntax3) :=
  0 < s.1.length ∧ 2 ≤ s.2.length ∧ s.2.length%2=0 ∧
    bit s (s.1.length-1) = false ∧ scopeCheck s = true

instance (s : Syntax3) : Decidable (Normal s) := by unfold Normal; infer_instance

theorem scope_iff (s : Syntax3) : scopeCheck s = true ↔
    ∀ c, c < s.2.length → ∀ i, i < 3 → (entryAt s c i).1 < s.1.length := by
  simp only [scopeCheck,List.all_eq_true,List.mem_range,decide_eq_true_eq]

def formula (s : Syntax3) (g : Normal s) : Formula where
  n := s.1.length
  m := s.2.length
  depth := g.1
  pairs := g.2.1
  even := g.2.2.1
  universal := bit s
  outer := g.2.2.2.1
  variableAt c i := (entryAt s c i).1
  positive c i := (entryAt s c i).2
  scope := (scope_iff s).mp g.2.2.2.2

def read (x : Stream) : Option Formula := do
  let (s,[]) ← sourceCode.get x | none
  if h : Normal s ∧ sourceCode.put s = x then some (formula s h.1) else none

def ofFormula (f : Formula) : Syntax3 :=
  let atLit := fun c i => (f.variableAt c i, f.positive c i)
  (List.ofFn (fun j : Fin f.n => f.universal j),
    List.ofFn (fun c : Fin f.m => (atLit c 0,atLit c 1,atLit c 2)))

def write (f : Formula) : Stream := sourceCode.put (ofFormula f)

theorem sizes (f : Formula) :
    (ofFormula f).1.length=f.n ∧ (ofFormula f).2.length=f.m := by
  simp [ofFormula]

theorem bit_eq {i : Nat} (h : i < f.n) : bit (ofFormula f) i = f.universal i := by
  simp [ofFormula,bit,h]

theorem entry_eq {c i : Nat} (u : c < f.m) (v : i < 3) :
    entryAt (ofFormula f) c i = (f.variableAt c i,f.positive c i) := by
  rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl <;>
    simp [entryAt,ofFormula,u]

theorem normal (f : Formula) : Normal (ofFormula f) := by
  rw [Normal,(sizes f).1,(sizes f).2,scope_iff,(sizes f).1,(sizes f).2]
  refine ⟨f.depth,f.pairs,f.even,(bit_eq (by have := f.depth; omega)).trans f.outer,?_⟩
  intro c u i v
  rw [entry_eq u v]
  exact f.scope c u i v

def restore (f : Formula) := formula (ofFormula f) (normal f)

theorem read_write (f : Formula) : read (write f) = some (restore f) := by
  have m := sourceCode.inverse (ofFormula f) []
  rw [List.append_nil] at m
  rw [read,write,m]
  simp [normal,restore]

theorem restore_sizes (f : Formula) : (restore f).n=f.n ∧ (restore f).m=f.m := sizes f

theorem restore_matrix (f : Formula) (a : Assignment) : Matrix (restore f) a ↔ Matrix f a := by
  have eq (c i : Nat) (u : c < f.m) (v : i < 3) :
      literal (restore f) a c i ↔ literal f a c i := by
    change (a (entryAt (ofFormula f) c i).1 ↔ (entryAt (ofFormula f) c i).2 = true) ↔ _
    rw [entry_eq u v]
    rfl
  rw [Matrix,Matrix,(restore_sizes f).2]
  constructor <;> intro h c u <;> obtain ⟨i,v,w⟩ := h c u
  · exact ⟨i,v,(eq c i u v).mp w⟩
  exact ⟨i,v,(eq c i u v).mpr w⟩

theorem restore_eval (f : Formula) (a : Assignment) (j : Nat) (u : j ≤ f.n) :
    Eval (restore f) j a ↔ Eval f j a := by
  induction j generalizing a with
  | zero => exact restore_matrix f a
  | succ j ih =>
    have q : (restore f).universal j = f.universal j := bit_eq (by omega)
    rw [Eval,Eval,q]
    split <;> simp only [ih _ (by omega)]

theorem restore_truth (f : Formula) : Truth (restore f) ↔ Truth f := by
  rw [Truth,Truth,(restore_sizes f).1]
  exact restore_eval f _ _ (by omega)

theorem read_size {s : Stream} (h : read s = some f) : f.n ≤ s.length ∧ f.m ≤ s.length := by
  have form : ∃ x, ∃ g : Normal x, f=formula x g ∧ sourceCode.put x = s := by
    unfold read at h
    cases t : sourceCode.get s with
    | none => simp [t] at h
    | some q =>
      obtain ⟨x,tail⟩ := q
      cases tail with
      | cons => simp [t] at h
      | nil =>
        rw [t] at h
        change (if g : Normal x ∧ sourceCode.put x = s then some (formula x g.1) else none) = some f at h
        split at h
        · rename_i w; exact ⟨x,w.1,(Option.some.inj h).symm,w.2⟩
        contradiction
  obtain ⟨⟨u,v⟩,g,rfl,e⟩ := form
  rw [← e,sourceCode,pair_size]
  change u.length ≤ (rowsPut flag u).length+(rowsPut clauseCode v).length ∧
    v.length ≤ (rowsPut flag u).length+(rowsPut clauseCode v).length
  have := rows_min flag u; have := rows_min clauseCode v; omega

end Source

end Endpoint
end Rails
end Unified
