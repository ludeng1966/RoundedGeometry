import BitSearch

/-! Concatenation of polynomially many uniformly computable fields.
The body may have variable output length. Its execution polynomial
provides a common bound even on branches returning the empty word. -/
namespace Uniform
open Counting
variable {X Y Z : Type} {μ : X → Nat} {f g h : X → Nat} {m n k i j : Nat}
variable {E : Env X} {G : Env Y} {F : Env Z} {r : Y → X}
variable {u v w : X → Word} {x : X} {s : Bank}
variable {a b : X → Bool}

def Piece (E : Env X) (f : X → Nat) (d : X → Nat → Word) :=
  ∀ {Y : Type} {G : Env Y} {r : Y → X} {i : Y → Nat}, Ext E G r →
    (∀ y, i y<f (r y)) → Num G i → Calc G (fun y => d (r y) (i y))

variable {d : X → Nat → Word}

theorem Piece.bound (n : Num E f) (h : Piece E f d) :
    ∃ q, Poly q ∧ ∀ x i, i<f x → (d x i).length ≤ q (E.size x) := by
  let Y := {v : X × Nat // v.2<f v.1}
  let r : Y → X := fun y => y.val.1
  let i : Y → Nat := fun y => y.val.2
  let G : Env Y := ⟨fun y => E.size (r y),E.top+1,fun y => set (E.bank (r y)) E.top (unary (i y))⟩
  have t : Ext E G r :=
    ⟨Nat.le_succ _,fun _ j g => off_set _ _ (Nat.ne_of_lt g),.base _⟩
  have k : Num G i := by
    apply Calc.input (i:=E.top) (Nat.lt_succ_self _) _ (by intro y;exact at_set ..)
    simp only [unary_len]
    exact (n.size.pull t.size).le (fun y => Nat.le_of_lt y.property)
  obtain ⟨q,b,g⟩ := (h t (fun y => y.property) k).size
  exact ⟨q,b,fun x j e => g ⟨(x,j),e⟩⟩

theorem fields_bound {d : Nat → Word} (h : ∀ i, i<n → (d i).length ≤ k) :
    (fields n d).length ≤ n*k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [fields_succ,List.length_append,Nat.succ_mul]
    exact Nat.add_le_add (ih (fun i l => h i (by omega))) (h n (by omega))

theorem Num.chunks (n : Num E f) (h : Piece E f d) :
    Calc E (fun x => (List.range (f x)).flatMap (d x)) := by
  obtain ⟨q,c,g⟩ := Piece.bound (d:=d) n @h
  have z : Small E.size (fun x => q (E.size x)) := ⟨q,c,fun _ => Nat.le_refl _⟩
  apply Calc.loop (state:=fun x j => Uniform.fields j (d x)) n (Calc.nil _) (n.size.mul z)
  · intro x j l
    exact Nat.le_trans (fields_bound (k:=q (E.size x)) (fun i b => g x i (by omega)))
      (Nat.mul_le_mul_right _ l)
  intro Y G r j l b i old
  exact (old.append (h l b i)).eq (by intro y;rw [fields_succ])

end Uniform
