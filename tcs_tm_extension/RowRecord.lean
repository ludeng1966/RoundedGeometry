import RowSummary
import PhaseStorage

/-! Optional summaries and a uniform bound on their encoded size.
No bound on the number of calls is used to bound an individual record. -/
namespace Uniform
open Counting
variable {X Y Z : Type} {μ : X → Nat} {f g h : X → Nat} {m n k i j : Nat}
variable {E : Env X} {G : Env Y} {F : Env Z} {r : Y → X}
variable {u v w : X → Word} {x : X} {s : Bank}
variable {a b : X → Bool}
open Wiring.Phase.Slices
namespace Border
variable {s₁ s₂ : Fin 3} {l t : (x : X) → Port (Fin (f x))}
variable {p q : (x : X) → State (Fin (f x))}
variable {P : (x : X) → List (Hub (Fin (f x)) × Hub (Fin (f x)))} 
open Wiring.Phase.DAG
abbrev Incoming (f : X → Nat) := (x : X) → Option (State (Fin (f x)))
variable {u₁ u₂ : Incoming f}

def contents {n : Nat} (p : Option (State (Fin n))) := p.getD ⟨[],0⟩
def record {n : Nat} (k : Nat) (p : Option (State (Fin n))) :=
  p.isSome::encoded k (contents p)

def Saved (E : Env X) (g : X → Nat) (u : Incoming f) :=
  Calc E (fun x => record (g x) (u x))

theorem Saved.read (a : Saved E g u₁) (k : Num E g) :
    Bit E (fun x => (u₁ x).isSome) ∧ Held E g (fun x => contents (u₁ x)) :=
  ⟨Calc.head a false,(held k).mp (Calc.tail a)⟩

theorem Saved.lift (a : Saved E g u₁) (e : Ext E G r) :
    Saved G (fun y => g (r y)) (fun y => u₁ (r y)) := Calc.lift a e

theorem Saved.data (a : Saved E g u₁) : Calc E (fun x => record (g x) (u₁ x)) := a

theorem Saved.empty (k : Num E g) (f : X → Nat) :
    Saved (f:=f) E g (fun _ => none) := by
  have b : Held (f:=f) E g (fun _ => ⟨[],0⟩) :=
    ⟨Roster.nil _ _,(Binary.const 0).eq (by simp)⟩
  exact ((held k).mpr b).push false

theorem Saved.some (k : Num E g) (a : Held E g p) : Saved E g (fun x => some (p x)) :=
  ((held k).mpr a).push true

theorem Saved.choose (t : Bit E a) (x : Saved E g u₁) (y : Saved E g u₂) :
    Saved E g (fun z => if a z then u₁ z else u₂ z) :=
  (t.ite x.data y.data).eq (by intro z;dsimp only;split <;> rfl)

theorem Saved.join (a : Saved E g u₁) (b : Saved E g u₂) (h : Num E f) (k : Num E g) :
    Saved E g (fun x => chain (rows (f x)) (u₁ x) (u₂ x)) := by
  obtain ⟨l,p⟩ := a.read k
  obtain ⟨r,q⟩ := b.read k
  apply (l.ite (r.ite (Saved.some k (p.glue q h k)).data a.data) b.data).eq
  intro x
  dsimp only
  cases u₁ x <;> cases u₂ x <;> rfl

def Short {n : Nat} (p : Option (State (Fin n))) :=
  (contents p).links.length ≤ (2*n+2)^2

theorem short_none (n : Nat) : Short (n:=n) none := Nat.zero_le _

theorem short_base (r : Port (Fin n) → Port (Fin n) → Bool) :
    Short (some (base (rows n) r)) := by
  have h := Wiring.Phase.Guards.Front.Cost.table_width (rows n) r
  rw [rows,List.length_finRange] at h;exact h

theorem short_join {p q : Option (State (Fin n))} (a : Short p) (b : Short q) :
    Short (chain (rows n) p q) := by
  cases p with
  | none => exact b
  | some p =>
    cases q with
    | none => exact a
    | some q =>
      have h := Wiring.Phase.Guards.Front.Cost.glue_width (rows n) p q
      rw [rows,List.length_finRange] at h;exact h

theorem short_power {p : Option (State (Fin n))} (a : Short p) (s : Schedule) :
    Short (power none p (chain (rows n)) s) := by
  induction s with
  | zero => exact short_none _
  | bit u b ih =>
    cases b
    · exact short_join ih ih
    exact short_join a (short_join ih ih)

def relationCap (n : Nat) := (2*n+2)^2 * (2*(3*(n+2)+1)+1)
def cellCap (n k : Nat) := 2*relationCap n+k+2

theorem capTag (a : Port (Fin n)) : (tag a).length≤n+2 := by
  rcases a with b|⟨t,i⟩ <;> simp [tag] <;> omega

theorem cellWidth {p : Option (State (Fin n))} (a : Short p) (k : Nat) :
    (record k p).length ≤ cellCap n k := by
  let T := fun x : Port (Fin n) × Port (Fin n) => TM.wrap (tag x.1) (tag x.2)
  have h (x) : (T x).length ≤ 3*(n+2)+1 := by
    have := capTag x.1;have := capTag x.2
    simp [T,TM.wrap];omega
  have b : (block T (contents p).links).length ≤ relationCap n :=
    Nat.le_trans (Block.bound T _ (fun x _ => h x)) (Nat.mul_le_mul_right _ a)
  unfold T at b
  simp only [record,encoded,List.length_cons,TM.wrap,List.length_append,header_length,digits_len,
    cellCap] at b ⊢
  omega

theorem cellsSmall (a : Small μ f) (b : Small μ g) :
    Small μ (fun x => cellCap (f x) (g x)) :=
  (((Small.const 2).mul (((((Small.const 2).mul a).add (.const 2)).pow 2).mul
    (((Small.const 2).mul (((Small.const 3).mul (a.add (.const 2))).add (.const 1))).add
      (.const 1)))).add b).add (.const 2)

end Border
end Uniform
